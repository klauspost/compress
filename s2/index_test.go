package s2_test

import (
	"bytes"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"math/rand"
	"os"
	"sync"
	"testing"

	"github.com/klauspost/compress/s2"
)

func TestIndexLoadStreamBounds(t *testing.T) {
	trailer := func(size uint32) []byte {
		b := make([]byte, 4)
		binary.LittleEndian.PutUint32(b, size)
		return append(b, s2.S2IndexTrailer...)
	}
	for _, tt := range []struct {
		name string
		data []byte
		want error
	}{
		{"empty", nil, s2.ErrUnsupported},
		{"one byte", make([]byte, 1), s2.ErrUnsupported},
		{"short trailer", make([]byte, 9), s2.ErrUnsupported},
		{"missing signature", make([]byte, 10), s2.ErrUnsupported},
		{"index exceeds stream", trailer(11), io.ErrUnexpectedEOF},
		{"maximum index exceeds stream", trailer(1<<24 + 3), io.ErrUnexpectedEOF},
		{"invalid index size", trailer(1<<24 + 4), s2.ErrCorrupt},
	} {
		t.Run(tt.name, func(t *testing.T) {
			var index s2.Index
			if err := index.LoadStream(bytes.NewReader(tt.data)); err != tt.want {
				t.Fatalf("got %v, want %v", err, tt.want)
			}
		})
	}
}

func TestIndexStreamShortSkippable(t *testing.T) {
	data := []byte("hello, world")
	var buf bytes.Buffer
	w := s2.NewWriter(&buf)
	if _, err := w.Write(data); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	stream := buf.Bytes()

	// The Writer pads with chunks shorter than a checksum,
	// such as the 1 byte padding chunk WriterPadding(2) needs here.
	var padded bytes.Buffer
	w = s2.NewWriter(&padded, s2.WriterPadding(2))
	if _, err := w.Write(data[:7]); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	if _, err := s2.IndexStream(&padded); err != nil {
		t.Errorf("WriterPadding(2): %v", err)
	}

	for _, chunkType := range []byte{0x80, 0xfe} {
		for n := range 4 {
			t.Run(fmt.Sprintf("type=%#x,len=%d", chunkType, n), func(t *testing.T) {
				in := append(bytes.Clone(stream), chunkType, byte(n), 0, 0)
				in = append(in, make([]byte, n)...)
				if _, err := io.ReadAll(s2.NewReader(bytes.NewReader(in))); err != nil {
					t.Fatal("Reader:", err)
				}
				idx, err := s2.IndexStream(bytes.NewReader(in))
				if err != nil {
					t.Fatal("IndexStream:", err)
				}
				var index s2.Index
				if _, err := index.Load(idx); err != nil {
					t.Fatal(err)
				}
				if index.TotalCompressed != int64(len(in)) || index.TotalUncompressed != int64(len(data)) {
					t.Fatalf("got sizes %d/%d, want %d/%d", index.TotalCompressed, index.TotalUncompressed, len(in), len(data))
				}
			})
		}
	}

	// Data chunks must still hold a checksum.
	for _, chunkType := range []byte{0x00, 0x01} {
		in := append(bytes.Clone(stream), chunkType, 3, 0, 0, 0, 0, 0)
		if _, err := s2.IndexStream(bytes.NewReader(in)); err != s2.ErrCorrupt {
			t.Errorf("type=%#x: got %v, want %v", chunkType, err, s2.ErrCorrupt)
		}
	}
}

func TestIndexStreamTruncatedBlockLen(t *testing.T) {
	var buf bytes.Buffer
	w := s2.NewWriter(&buf)
	if _, err := w.Write(bytes.Repeat([]byte("hello, world "), 100)); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	// Compressed chunks after a compressed block, with no block length and a truncated one.
	for _, body := range [][]byte{nil, {0x80}} {
		in := append(bytes.Clone(buf.Bytes()), 0x00, byte(4+len(body)), 0, 0, 0, 0, 0, 0)
		in = append(in, body...)
		if _, err := io.ReadAll(s2.NewReader(bytes.NewReader(in))); err != s2.ErrCorrupt {
			t.Errorf("body %x: Reader: got %v, want %v", body, err, s2.ErrCorrupt)
		}
		if _, err := s2.IndexStream(bytes.NewReader(in)); err != s2.ErrCorrupt {
			t.Errorf("body %x: IndexStream: got %v, want %v", body, err, s2.ErrCorrupt)
		}
	}
}

func TestReadSeekerShortStream(t *testing.T) {
	for _, size := range []int{0, 1, 9} {
		t.Run(fmt.Sprint(size), func(t *testing.T) {
			input := bytes.NewReader(make([]byte, size))
			if _, err := input.Seek(int64(size), io.SeekStart); err != nil {
				t.Fatal(err)
			}
			if _, err := s2.NewReader(input).ReadSeeker(false, nil); err != nil {
				t.Fatal(err)
			}
			if pos, err := input.Seek(0, io.SeekCurrent); err != nil || pos != int64(size) {
				t.Fatalf("position = %d, err = %v", pos, err)
			}
			_, err := s2.NewReader(bytes.NewReader(make([]byte, size))).ReadSeeker(true, nil)
			want := s2.ErrCantSeek{Reason: "input stream does not contain an index"}
			if err != want {
				t.Fatalf("got %v, want %v", err, want)
			}
		})
	}
}

// A failed ReadSeeker must leave the Reader readable from where it was.
func TestReadSeekerFailedIndex(t *testing.T) {
	src := make([]byte, 1<<20)
	rng := rand.New(rand.NewSource(1))
	for i := range src {
		src[i] = byte(rng.Intn(4))
	}
	encode := func(src []byte, opts ...s2.WriterOption) []byte {
		var buf bytes.Buffer
		w := s2.NewWriter(&buf, append(opts, s2.WriterBlockSize(64<<10))...)
		if _, err := w.Write(src); err != nil {
			t.Fatal(err)
		}
		if err := w.Close(); err != nil {
			t.Fatal(err)
		}
		return buf.Bytes()
	}
	indexed := encode(src, s2.WriterAddIndex())
	// Break the header of the index, but leave the trailer that locates it.
	corrupted := bytes.Clone(indexed)
	corrupted[bytes.LastIndex(corrupted, []byte(s2.S2IndexHeader))-4] = 0xfe

	for _, tt := range []struct {
		name   string
		stream []byte
		index  []byte
		random bool
		reason string
		// retry is set if the index in the stream can be used instead.
		retry bool
	}{
		{name: "no index", stream: encode(src), random: true, reason: "input stream does not contain an index"},
		{name: "corrupt stream index", stream: corrupted, random: true, reason: "reading index returned: s2: corrupt input"},
		{name: "corrupt stream index forward", stream: corrupted, reason: "reading index returned: s2: corrupt input"},
		{name: "corrupt custom index", stream: indexed, index: []byte("not an index, but long enough"), random: true, reason: "loading index returned: s2: corrupt input", retry: true},
	} {
		// Read some of the stream first, as the input must not be rewound to the start.
		for _, skip := range []int{0, 100 << 10} {
			t.Run(fmt.Sprintf("%s/skip=%d", tt.name, skip), func(t *testing.T) {
				input := bytes.NewReader(tt.stream)
				dec := s2.NewReader(input)
				if _, err := io.ReadFull(dec, make([]byte, skip)); err != nil {
					t.Fatal(err)
				}
				before, _ := input.Seek(0, io.SeekCurrent)
				want := s2.ErrCantSeek{Reason: tt.reason}
				if _, err := dec.ReadSeeker(tt.random, tt.index); err != want {
					t.Fatalf("got %v, want %v", err, want)
				}
				if after, _ := input.Seek(0, io.SeekCurrent); after != before {
					t.Errorf("input moved from %d to %d", before, after)
				}

				got := make([]byte, 1000)
				if _, err := io.ReadFull(dec, got); err != nil {
					t.Fatal(err)
				}
				if !bytes.Equal(got, src[skip:skip+len(got)]) {
					t.Fatal("read after the failure returned wrong data")
				}
				skip += len(got)

				rs, err := dec.ReadSeeker(true, nil)
				if (err == nil) != tt.retry {
					t.Fatalf("second ReadSeeker returned %v", err)
				}
				if tt.retry {
					skip = 700 << 10
					if _, err := rs.Seek(int64(skip), io.SeekStart); err != nil {
						t.Fatal(err)
					}
				}
				got, err = io.ReadAll(dec)
				if err != nil {
					t.Fatal(err)
				}
				if !bytes.Equal(got, src[skip:]) {
					t.Fatalf("read %d bytes, want the remaining %d", len(got), len(src)-skip)
				}
			})
		}
	}

	// The input can't be read on then, so this must not be reported as just a bad index.
	t.Run("position not restored", func(t *testing.T) {
		dec := s2.NewReader(noSeekStart{bytes.NewReader(corrupted)})
		want := s2.ErrCantSeek{Reason: "resetting stream returned: " + errNoSeekStart.Error()}
		if _, err := dec.ReadSeeker(true, nil); err != want {
			t.Fatalf("got %v, want %v", err, want)
		}
	})

	t.Run("keeps loaded index", func(t *testing.T) {
		dec := s2.NewReader(bytes.NewReader(indexed))
		rs, err := dec.ReadSeeker(true, nil)
		if err != nil {
			t.Fatal(err)
		}
		// The index of another stream, invalid only in its last byte.
		other, err := s2.IndexStream(bytes.NewReader(encode(src[:len(src)/2])))
		if err != nil {
			t.Fatal(err)
		}
		other[len(other)-1]++
		if _, err := dec.ReadSeeker(true, other); err == nil {
			t.Fatal("ReadSeeker succeeded")
		}
		if pos, err := rs.Seek(0, io.SeekEnd); err != nil || pos != int64(len(src)) {
			t.Fatalf("Seek to end returned %d, %v, want %d", pos, err, len(src))
		}
	})
}

var errNoSeekStart = errors.New("cannot seek from start")

// noSeekStart fails to seek to an absolute position.
type noSeekStart struct{ *bytes.Reader }

func (r noSeekStart) Seek(offset int64, whence int) (int64, error) {
	if whence == io.SeekStart {
		return 0, errNoSeekStart
	}
	return r.Reader.Seek(offset, whence)
}

func ExampleIndex_Load() {
	fatalErr := func(err error) {
		if err != nil {
			panic(err)
		}
	}

	// Create a test corpus
	tmp := make([]byte, 5<<20)
	rng := rand.New(rand.NewSource(0xbeefcafe))
	rng.Read(tmp)
	// Make it compressible...
	for i, v := range tmp {
		tmp[i] = '0' + v&3
	}
	// Compress it...
	var buf bytes.Buffer
	// We use smaller blocks just for the example...
	enc := s2.NewWriter(&buf, s2.WriterBlockSize(100<<10))
	err := enc.EncodeBuffer(tmp)
	fatalErr(err)

	// Close and get index...
	idxBytes, err := enc.CloseIndex()
	fatalErr(err)

	// This is our compressed stream...
	compressed := buf.Bytes()

	var once sync.Once
	for wantOffset := int64(0); wantOffset < int64(len(tmp)); wantOffset += 555555 {
		// Let's assume we want to read from uncompressed offset 'i'
		// and we cannot seek in input, but we have the index.
		want := tmp[wantOffset:]

		// Load the index.
		var index s2.Index
		_, err = index.Load(idxBytes)
		fatalErr(err)

		// Find offset in file:
		compressedOffset, uncompressedOffset, err := index.Find(wantOffset)
		fatalErr(err)

		// Offset the input to the compressed offset.
		// Notice how we do not provide any bytes before the offset.
		input := io.Reader(bytes.NewBuffer(compressed[compressedOffset:]))
		if _, ok := input.(io.Seeker); !ok {
			// Notice how the input cannot be seeked...
			once.Do(func() {
				fmt.Println("Input does not support seeking...")
			})
		} else {
			panic("did you implement seeking on bytes.Buffer?")
		}

		// When creating the decoder we must specify that it should not
		// expect a stream identifier at the beginning og the frame.
		dec := s2.NewReader(input, s2.ReaderIgnoreStreamIdentifier())

		// We now have a reader, but it will start outputting at uncompressedOffset,
		// and not the actual offset we want, so skip forward to that.
		toSkip := wantOffset - uncompressedOffset
		err = dec.Skip(toSkip)
		fatalErr(err)

		// Read the rest of the stream...
		got, err := io.ReadAll(dec)
		fatalErr(err)
		if bytes.Equal(got, want) {
			fmt.Println("Successfully skipped forward to", wantOffset)
		} else {
			fmt.Println("Failed to skip forward to", wantOffset)
		}
	}
	// OUTPUT:
	//Input does not support seeking...
	//Successfully skipped forward to 0
	//Successfully skipped forward to 555555
	//Successfully skipped forward to 1111110
	//Successfully skipped forward to 1666665
	//Successfully skipped forward to 2222220
	//Successfully skipped forward to 2777775
	//Successfully skipped forward to 3333330
	//Successfully skipped forward to 3888885
	//Successfully skipped forward to 4444440
	//Successfully skipped forward to 4999995
}

func TestSeeking(t *testing.T) {
	compressed := bytes.Buffer{}

	// Use small blocks so there are plenty of them.
	enc := s2.NewWriter(&compressed, s2.WriterBlockSize(16<<10))
	var nElems = 1_000_000
	var testSizes = []int{100, 1_000, 10_000, 20_000, 100_000, 200_000, 400_000}
	if testing.Short() {
		nElems = 100_000
		testSizes = []int{100, 1_000, 10_000, 20_000}
	}
	testSizes = append(testSizes, nElems-1)
	//24 bytes per item plus \n = 25 bytes per record
	for i := 0; i < nElems; i++ {
		fmt.Fprintf(enc, "Item %019d\n", i)
	}

	index, err := enc.CloseIndex()
	if err != nil {
		t.Fatal(err)
	}

	// Test trimming
	slim := s2.RemoveIndexHeaders(index)
	if slim == nil {
		t.Error("Removing headers failed")
	}
	restored := s2.RestoreIndexHeaders(slim)
	if !bytes.Equal(restored, index) {
		t.Errorf("want %s, got %s", hex.EncodeToString(index), hex.EncodeToString(restored))
	}
	t.Logf("Saved %d bytes", len(index)-len(slim))

	for _, skip := range testSizes {
		t.Run(fmt.Sprintf("noSeekSkip=%d", skip), func(t *testing.T) {
			dec := s2.NewReader(io.NopCloser(bytes.NewReader(compressed.Bytes())))
			seeker, err := dec.ReadSeeker(false, nil)
			if err != nil {
				t.Fatal(err)
			}
			buf := make([]byte, 25)
			for rec := 0; rec < nElems; rec += skip {
				offset := int64(rec * 25)
				//t.Logf("Reading record %d", rec)
				_, err := seeker.Seek(offset, io.SeekStart)
				if err != nil {
					t.Fatalf("Failed to seek: %v", err)
				}
				_, err = io.ReadFull(dec, buf)
				if err != nil {
					t.Fatalf("Failed to seek: %v", err)
				}
				expected := fmt.Sprintf("Item %019d\n", rec)
				if string(buf) != expected {
					t.Fatalf("Expected %q, got %q", expected, buf)
				}
			}
		})
		t.Run(fmt.Sprintf("seekSkip=%d", skip), func(t *testing.T) {
			dec := s2.NewReader(io.ReadSeeker(bytes.NewReader(compressed.Bytes())))
			seeker, err := dec.ReadSeeker(false, nil)
			if err != nil {
				t.Fatal(err)
			}
			buf := make([]byte, 25)
			for rec := 0; rec < nElems; rec += skip {
				offset := int64(rec * 25)
				//t.Logf("Reading record %d", rec)
				_, err := seeker.Seek(offset, io.SeekStart)
				if err != nil {
					t.Fatalf("Failed to seek: %v", err)
				}
				_, err = io.ReadFull(dec, buf)
				if err != nil {
					t.Fatalf("Failed to seek: %v", err)
				}
				expected := fmt.Sprintf("Item %019d\n", rec)
				if string(buf) != expected {
					t.Fatalf("Expected %q, got %q", expected, buf)
				}
			}
		})
		t.Run(fmt.Sprintf("noSeekIndexSkip=%d", skip), func(t *testing.T) {
			dec := s2.NewReader(io.NopCloser(bytes.NewReader(compressed.Bytes())))
			seeker, err := dec.ReadSeeker(false, index)
			if err != nil {
				t.Fatal(err)
			}
			buf := make([]byte, 25)
			for rec := 0; rec < nElems; rec += skip {
				offset := int64(rec * 25)
				//t.Logf("Reading record %d", rec)
				_, err := seeker.Seek(offset, io.SeekStart)
				if err != nil {
					t.Fatalf("Failed to seek: %v", err)
				}
				_, err = io.ReadFull(dec, buf)
				if err != nil {
					t.Fatalf("Failed to seek: %v", err)
				}
				expected := fmt.Sprintf("Item %019d\n", rec)
				if string(buf) != expected {
					t.Fatalf("Expected %q, got %q", expected, buf)
				}
			}
		})
		t.Run(fmt.Sprintf("seekIndexSkip=%d", skip), func(t *testing.T) {
			dec := s2.NewReader(io.ReadSeeker(bytes.NewReader(compressed.Bytes())))

			seeker, err := dec.ReadSeeker(false, index)
			if err != nil {
				t.Fatal(err)
			}
			buf := make([]byte, 25)
			for rec := 0; rec < nElems; rec += skip {
				offset := int64(rec * 25)
				//t.Logf("Reading record %d", rec)
				_, err := seeker.Seek(offset, io.SeekStart)
				if err != nil {
					t.Fatalf("Failed to seek: %v", err)
				}
				_, err = io.ReadFull(dec, buf)
				if err != nil {
					t.Fatalf("Failed to seek: %v", err)
				}
				expected := fmt.Sprintf("Item %019d\n", rec)
				if string(buf) != expected {
					t.Fatalf("Expected %q, got %q", expected, buf)
				}
			}
		})
	}
	// Test seek current
	t.Run("seekCurrent", func(t *testing.T) {
		dec := s2.NewReader(io.ReadSeeker(bytes.NewReader(compressed.Bytes())))

		seeker, err := dec.ReadSeeker(true, index)
		if err != nil {
			t.Fatal(err)
		}
		buf := make([]byte, 25)
		rng := rand.New(rand.NewSource(0))
		var currentOff int64
		for i := 0; i < nElems/10; i++ {
			rec := rng.Intn(nElems)
			offset := int64(rec * 25)
			//t.Logf("Reading record %d", rec)
			absOff, err := seeker.Seek(offset-currentOff, io.SeekCurrent)
			if err != nil {
				t.Fatalf("Failed to seek: %v", err)
			}
			if absOff != offset {
				t.Fatalf("Unexpected seek offset: want %v, got %v", offset, absOff)
			}
			_, err = io.ReadFull(dec, buf)
			if err != nil {
				t.Fatalf("Failed to seek: %v", err)
			}
			expected := fmt.Sprintf("Item %019d\n", rec)
			if string(buf) != expected {
				t.Fatalf("Expected %q, got %q", expected, buf)
			}
			// Adjust offset
			currentOff = offset + int64(len(buf))
		}
	})
	// Test ReadAt
	t.Run("ReadAt", func(t *testing.T) {
		dec := s2.NewReader(io.ReadSeeker(bytes.NewReader(compressed.Bytes())))

		seeker, err := dec.ReadSeeker(true, index)
		if err != nil {
			t.Fatal(err)
		}
		buf := make([]byte, 25)
		rng := rand.New(rand.NewSource(0))
		for i := 0; i < nElems/10; i++ {
			rec := rng.Intn(nElems)
			offset := int64(rec * 25)
			n, err := seeker.ReadAt(buf, offset)
			if err != nil {
				t.Fatalf("Failed to seek: %v", err)
			}
			if n != len(buf) {
				t.Fatalf("Unexpected read length: want %v, got %v", len(buf), n)
			}
			expected := fmt.Sprintf("Item %019d\n", rec)
			if string(buf) != expected {
				t.Fatalf("Expected %q, got %q", expected, buf)
			}
		}
	})
}

// ExampleIndexStream shows an example of indexing a stream
// and indexing it after it has been written.
// The index can either be appended.
func ExampleIndexStream() {
	fatalErr := func(err error) {
		if err != nil {
			panic(err)
		}
	}

	// Create a test stream without index
	var streamName = ""
	tmp := make([]byte, 5<<20)
	{
		rng := rand.New(rand.NewSource(0xbeefcafe))
		rng.Read(tmp)
		// Make it compressible...
		for i, v := range tmp {
			tmp[i] = '0' + v&3
		}
		// Compress it...
		output, err := os.CreateTemp("", "IndexStream")
		streamName = output.Name()
		fatalErr(err)

		// We use smaller blocks just for the example...
		enc := s2.NewWriter(output, s2.WriterSnappyCompat())
		err = enc.EncodeBuffer(tmp)
		fatalErr(err)

		// Close and get index...
		err = enc.Close()
		fatalErr(err)
		err = output.Close()
		fatalErr(err)
	}

	// Open our compressed stream without an index...
	stream, err := os.Open(streamName)
	fatalErr(err)
	defer stream.Close()

	var indexInput = io.Reader(stream)
	var indexOutput io.Writer
	var indexedName string

	// Should index be combined with stream by appending?
	// This could also be done by appending to an os.File
	// If not it will be written to a separate file.
	const combineOutput = false

	// Function to easier use defer.
	func() {
		if combineOutput {
			output, err := os.CreateTemp("", "IndexStream-Combined")
			fatalErr(err)
			defer func() {
				fatalErr(output.Close())
				if false {
					fi, err := os.Stat(output.Name())
					fatalErr(err)
					fmt.Println("Combined:", fi.Size(), "bytes")
				} else {
					fmt.Println("Index saved")
				}
			}()

			// Everything read from stream will also be written to output.
			indexedName = output.Name()
			indexInput = io.TeeReader(stream, output)
			indexOutput = output
		} else {
			output, err := os.CreateTemp("", "IndexStream-Index")
			fatalErr(err)
			defer func() {
				fatalErr(output.Close())
				fi, err := os.Stat(output.Name())
				fatalErr(err)
				if false {
					fmt.Println("Index:", fi.Size(), "bytes")
				} else {
					fmt.Println("Index saved")
				}
			}()
			indexedName = output.Name()
			indexOutput = output
		}

		// Index the input
		idx, err := s2.IndexStream(indexInput)
		fatalErr(err)

		// Write the index
		_, err = indexOutput.Write(idx)
		fatalErr(err)
	}()

	if combineOutput {
		// Read from combined stream only.
		stream, err := os.Open(indexedName)
		fatalErr(err)
		defer stream.Close()
		// Create a reader with the input.
		// We assert that the stream is an io.ReadSeeker.
		r := s2.NewReader(io.ReadSeeker(stream))

		// Request a ReadSeeker with random access.
		// This will load the index from the stream.
		rs, err := r.ReadSeeker(true, nil)
		fatalErr(err)

		_, err = rs.Seek(-10, io.SeekEnd)
		fatalErr(err)

		b, err := io.ReadAll(rs)
		fatalErr(err)
		if want := tmp[len(tmp)-10:]; !bytes.Equal(b, want) {
			fatalErr(fmt.Errorf("wanted %v, got %v", want, b))
		}
		fmt.Println("last 10 bytes read")

		_, err = rs.Seek(10, io.SeekStart)
		fatalErr(err)
		_, err = io.ReadFull(rs, b)
		fatalErr(err)
		if want := tmp[10:20]; !bytes.Equal(b, want) {
			fatalErr(fmt.Errorf("wanted %v, got %v", want, b))
		}
		fmt.Println("10 bytes at offset 10 read")
	} else {
		// Read from separate stream and index.
		stream, err := os.Open(streamName)
		fatalErr(err)
		defer stream.Close()
		// Create a reader with the input.
		// We assert that the stream is an io.ReadSeeker.
		r := s2.NewReader(io.ReadSeeker(stream))

		// Read the separate index.
		index, err := os.ReadFile(indexedName)
		fatalErr(err)

		// Request a ReadSeeker with random access.
		// The provided index will be used.
		rs, err := r.ReadSeeker(true, index)
		fatalErr(err)

		_, err = rs.Seek(-10, io.SeekEnd)
		fatalErr(err)

		b, err := io.ReadAll(rs)
		fatalErr(err)
		if want := tmp[len(tmp)-10:]; !bytes.Equal(b, want) {
			fatalErr(fmt.Errorf("wanted %v, got %v", want, b))
		}
		fmt.Println("last 10 bytes read")

		_, err = rs.Seek(10, io.SeekStart)
		fatalErr(err)
		_, err = io.ReadFull(rs, b)
		fatalErr(err)
		if want := tmp[10:20]; !bytes.Equal(b, want) {
			fatalErr(fmt.Errorf("wanted %v, got %v", want, b))
		}
		fmt.Println("10 bytes at offset 10 read")
	}

	// OUTPUT:
	// Index saved
	// last 10 bytes read
	// 10 bytes at offset 10 read
}

// TestRemoveIndexHeadersShortChunk feeds RemoveIndexHeaders chunk lengths that
// are too short to hold the header, size field and trailer it trims off. The
// chunk length is attacker controlled, so a nil return is required rather than
// a slice bounds panic.
func TestRemoveIndexHeadersShortChunk(t *testing.T) {
	// Valid index to splice a bad chunk length into.
	var compressed bytes.Buffer
	enc := s2.NewWriter(&compressed, s2.WriterBlockSize(4<<10))
	for i := range 1000 {
		fmt.Fprintf(enc, "Item %019d\n", i)
	}
	index, err := enc.CloseIndex()
	if err != nil {
		t.Fatal(err)
	}
	if s2.RemoveIndexHeaders(index) == nil {
		t.Fatal("removing headers from a valid index failed")
	}

	minChunkLen := len(s2.S2IndexHeader) + len(s2.S2IndexTrailer) + 4
	for _, chunkLen := range []int{0, 1, len(s2.S2IndexHeader) - 1, len(s2.S2IndexHeader), minChunkLen - 1} {
		t.Run(fmt.Sprintf("chunkLen=%d", chunkLen), func(t *testing.T) {
			b := append([]byte(nil), index...)
			b[1], b[2], b[3] = uint8(chunkLen), uint8(chunkLen>>8), uint8(chunkLen>>16)
			if got := s2.RemoveIndexHeaders(b); got != nil {
				t.Errorf("want nil, got %d bytes", len(got))
			}
		})
	}
}
