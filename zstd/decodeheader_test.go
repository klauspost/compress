package zstd

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"strings"
	"testing"
)

func TestHeader_Decode(t *testing.T) {
	zr := testCreateZipReader("testdata/headers.zip", t)

	// Regenerate golden data...
	const regen = false
	golden := make(map[string]Header)
	if !regen {
		b, err := os.ReadFile("testdata/headers-want.json.zst")
		if err != nil {
			t.Fatal(err)
		}
		dec, err := NewReader(nil)
		if err != nil {
			t.Fatal(err)
		}
		defer dec.Close()
		b, err = dec.DecodeAll(b, nil)
		if err != nil {
			t.Fatal(err)
		}
		err = json.Unmarshal(b, &golden)
		if err != nil {
			t.Fatal(err)
		}
	}

	for i, tt := range zr.File {
		if !strings.HasSuffix(t.Name(), "") {
			continue
		}
		if testing.Short() && i > 100 {
			break
		}

		t.Run(tt.Name, func(t *testing.T) {
			r, err := tt.Open()
			if err != nil {
				t.Error(err)
				return
			}
			defer r.Close()
			b, err := io.ReadAll(r)
			if err != nil {
				t.Error(err)
				return
			}
			want, ok := golden[tt.Name]
			var got Header
			err = got.Decode(b)
			if err != nil {
				if ok {
					t.Errorf("got unexpected error %v", err)
				}
				return
			}
			if regen {
				// errored entries are not set
				golden[tt.Name] = got
				return
			}
			if !ok {
				t.Errorf("want error, got result: %v", got)
			}
			if want != got {
				t.Errorf("header mismatch:\nwant %#v\ngot  %#v", want, got)
			}
		})
	}
	if regen {
		w, err := os.Create("testdata/headers-want.json.zst")
		if err != nil {
			t.Fatal(err)
		}
		defer w.Close()
		enc, err := NewWriter(w, WithEncoderLevel(SpeedBestCompression))
		if err != nil {
			t.Fatal(err)
		}
		b, err := json.Marshal(golden)
		if err != nil {
			t.Fatal(err)
		}
		enc.ReadFrom(bytes.NewBuffer(b))
		enc.Close()
		t.SkipNow()
	}
}

func TestHeader_AppendToWindowSize(t *testing.T) {
	// Every Window_Descriptor must survive Decode -> AppendTo -> Decode.
	for wd := range 256 {
		in := []byte{0x28, 0xb5, 0x2f, 0xfd, 0, byte(wd)}
		var h Header
		if err := h.Decode(in); err != nil {
			t.Fatal(err)
		}
		out, err := h.AppendTo(nil)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(in, out) {
			t.Errorf("window size %d: got header %x, want %x", h.WindowSize, out, in)
		}
	}
	// Sizes between descriptors round up to the next one.
	for _, tc := range []struct{ size, want uint64 }{
		{size: 1 << 10, want: 1 << 10},
		{size: 1<<10 + 1, want: 1<<10 + 1<<7},
		{size: 3 << 19, want: 3 << 19},
		{size: 1<<20 + 1, want: 1<<20 + 1<<17},
		{size: 1<<21 - 1, want: 1 << 21},
		{size: 1 << 21, want: 1 << 21},
		{size: 1 << 33, want: 1 << 33},
	} {
		h := Header{WindowSize: tc.size}
		out, err := h.AppendTo(nil)
		if err != nil {
			t.Fatal(err)
		}
		if err := h.Decode(out); err != nil {
			t.Fatal(err)
		}
		if h.WindowSize != tc.want {
			t.Errorf("window size %d: got %d, want %d", tc.size, h.WindowSize, tc.want)
		}
	}
}
