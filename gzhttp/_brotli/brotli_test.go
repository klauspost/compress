package gzbrotli

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"math/rand"
	"net/http"
	"net/http/httptest"
	"os"
	"runtime"
	"runtime/debug"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/andybalholm/brotli"
	"github.com/klauspost/compress/gzhttp"
)

// brClient accepts only brotli, so a response it decodes was brotli.
var brClient = &http.Client{Transport: gzhttp.Transport(http.DefaultTransport,
	gzhttp.TransportBrotliDecoder(newBrotliReader),
	gzhttp.TransportEnableZstd(false),
	gzhttp.TransportEnableGzip(false),
)}

type payload struct {
	name string
	data []byte
}

var payloads = sync.OnceValues(func() ([]payload, error) {
	js, err := os.ReadFile("../testdata/benchmark.json")
	if err != nil {
		return nil, err
	}
	// JSON with incompressible runs, so some meta-blocks are stored.
	rng := rand.New(rand.NewSource(1))
	var mixed []byte
	for len(mixed) < 4<<20 {
		mixed = append(mixed, js...)
		mixed = append(mixed, make([]byte, 16<<10)...)
		rng.Read(mixed[len(mixed)-16<<10:])
	}
	return []payload{
		{"empty", nil},
		{"1", js[:1]},
		{"below-minsize", js[:gzhttp.DefaultMinSize-1]},
		{"minsize", js[:gzhttp.DefaultMinSize]},
		{"4K", js[:4<<10]},
		{"json", js},
		{"mixed", mixed},
	}, nil
})

func testPayloads(t testing.TB) []payload {
	t.Helper()
	p, err := payloads()
	if err != nil {
		t.Fatal(err)
	}
	return p
}

func testPayload(t testing.TB, name string) []byte {
	t.Helper()
	for _, p := range testPayloads(t) {
		if p.name == name {
			return p.data
		}
	}
	t.Fatalf("no payload %q", name)
	return nil
}

func encode(t testing.TB, b []byte, opts brotli.WriterOptions) []byte {
	t.Helper()
	var buf bytes.Buffer
	w := brotli.NewWriterOptions(&buf, opts)
	if _, err := w.Write(b); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	return buf.Bytes()
}

func newRequestWrapper(t testing.TB) func(http.Handler) http.HandlerFunc {
	t.Helper()
	wrapper, err := gzhttp.NewWrapper(
		gzhttp.BrotliImplementation(brotliImpl),
		gzhttp.AllowCompressedRequests(true),
		gzhttp.AcceptRequestEncodings(gzhttp.EncodingGzip|gzhttp.EncodingBrotli),
		gzhttp.BrotliRequestDecoder(newBrotliReader),
	)
	if err != nil {
		t.Fatal(err)
	}
	return wrapper
}

// The adapter in adapter.go must be the one the README shows.
func TestREADMEAdapter(t *testing.T) {
	readme, err := os.ReadFile("../README.md")
	if err != nil {
		t.Fatal(err)
	}
	src, err := os.ReadFile("adapter.go")
	if err != nil {
		t.Fatal(err)
	}
	_, section, ok1 := strings.Cut(strings.ReplaceAll(string(readme), "\r\n", "\n"), "### Brotli\n")
	_, block, ok2 := strings.Cut(section, "```Go\n")
	block, _, ok3 := strings.Cut(block, "```\n")
	_, code, ok4 := strings.Cut(strings.ReplaceAll(string(src), "\r\n", "\n"), "package gzbrotli\n\n")
	if !ok1 || !ok2 || !ok3 || !ok4 {
		t.Fatal("adapter not found in README.md or adapter.go")
	}
	if code != block {
		t.Error("adapter.go differs from the adapter in ../README.md")
	}
}

func TestResponses(t *testing.T) {
	bodies := testPayloads(t)
	for _, level := range []int{0, 1, 4, 9, 11} {
		wrapper, err := gzhttp.NewWrapper(gzhttp.BrotliImplementation(brotliImpl), gzhttp.BrotliCompressionLevel(level))
		if err != nil {
			t.Fatal(err)
		}
		srv := httptest.NewServer(wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			for _, p := range bodies {
				if r.URL.Path == "/"+p.name {
					w.Write(p.data)
				}
			}
		})))
		for _, p := range bodies {
			t.Run(fmt.Sprintf("level=%d/%s", level, p.name), func(t *testing.T) {
				if level >= 10 && len(p.data) > 1<<20 && testing.Short() {
					t.Skip("slow in short mode")
				}
				resp, err := brClient.Get(srv.URL + "/" + p.name)
				if err != nil {
					t.Fatal(err)
				}
				got, err := io.ReadAll(resp.Body)
				resp.Body.Close()
				if err != nil {
					t.Fatal(err)
				}
				if !bytes.Equal(got, p.data) {
					t.Errorf("got %d bytes, want %d", len(got), len(p.data))
				}
				if want := len(p.data) >= gzhttp.DefaultMinSize; resp.Uncompressed != want {
					t.Errorf("decoded brotli: %v, want %v", resp.Uncompressed, want)
				}
			})
		}
		srv.Close()
	}
}

// Each flushed event must reach the client before the handler writes the next.
func TestStreaming(t *testing.T) {
	const events = 5
	next := make(chan struct{})
	wrapper, err := gzhttp.NewWrapper(gzhttp.BrotliImplementation(brotliImpl))
	if err != nil {
		t.Fatal(err)
	}
	srv := httptest.NewServer(wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "text/event-stream")
		for i := range events {
			fmt.Fprintf(w, "data: %d %s\n\n", i, strings.Repeat("x", 2000))
			w.(http.Flusher).Flush()
			select {
			case <-next:
			case <-r.Context().Done():
				return
			}
		}
	})))
	defer srv.Close()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	req, _ := http.NewRequestWithContext(ctx, http.MethodGet, srv.URL, nil)
	resp, err := brClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	if !resp.Uncompressed {
		t.Fatal("response was not brotli")
	}
	br := bufio.NewReader(resp.Body)
	for i := range events {
		line, err := br.ReadString('\n')
		if err != nil {
			t.Fatalf("event %d: %v", i, err)
		}
		if want := fmt.Sprintf("data: %d x", i); !strings.HasPrefix(line, want) {
			t.Fatalf("event %d: got %.20q, want prefix %q", i, line, want)
		}
		if _, err := br.ReadString('\n'); err != nil {
			t.Fatalf("event %d: %v", i, err)
		}
		select {
		case next <- struct{}{}:
		case <-ctx.Done():
			t.Fatalf("event %d: %v", i, ctx.Err())
		}
	}
	if rest, err := io.ReadAll(br); err != nil || len(rest) != 0 {
		t.Errorf("after the events: %d bytes, %v", len(rest), err)
	}
}

func TestRequests(t *testing.T) {
	var got []byte
	var gotCE string
	var readErr error
	handler := newRequestWrapper(t)(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		gotCE = r.Header.Get("Content-Encoding")
		got, readErr = io.ReadAll(r.Body)
	}))
	for _, opts := range []brotli.WriterOptions{
		{Quality: 0},
		{Quality: 4},
		{Quality: 11},
		{Quality: 5, LGWin: 10},
		{Quality: 5, LGWin: 24},
	} {
		for _, p := range testPayloads(t) {
			t.Run(fmt.Sprintf("q=%d,lgwin=%d/%s", opts.Quality, opts.LGWin, p.name), func(t *testing.T) {
				if opts.Quality >= 10 && len(p.data) > 1<<20 && testing.Short() {
					t.Skip("slow in short mode")
				}
				req := httptest.NewRequest(http.MethodPost, "/", bytes.NewReader(encode(t, p.data, opts)))
				req.Header.Set("Content-Encoding", "br")
				handler.ServeHTTP(httptest.NewRecorder(), req)
				if readErr != nil {
					t.Fatal(readErr)
				}
				if gotCE != "" {
					t.Errorf("Content-Encoding %q left on the request", gotCE)
				}
				if !bytes.Equal(got, p.data) {
					t.Errorf("got %d bytes, want %d", len(got), len(p.data))
				}
			})
		}
	}
}

// corruptStreams are not valid brotli streams.
func corruptStreams(t testing.TB) []payload {
	js := testPayload(t, "json")
	valid := encode(t, js, brotli.WriterOptions{Quality: 4})
	garbage := make([]byte, 1000)
	rand.New(rand.NewSource(2)).Read(garbage)
	return []payload{
		{"empty", nil},
		{"truncated", valid[:len(valid)/2]},
		{"trailing data", append(valid[:len(valid):len(valid)], 'x')},
		{"garbage", garbage},
		{"not compressed", js},
	}
}

// A corrupt stream gives a read error, and the decoder still works afterwards.
func TestCorruptStreams(t *testing.T) {
	js := testPayload(t, "json")
	valid := encode(t, js, brotli.WriterOptions{Quality: 4})

	var got []byte
	var readErr error
	handler := newRequestWrapper(t)(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		got, readErr = io.ReadAll(r.Body)
	}))
	request := func(body []byte) ([]byte, error) {
		req := httptest.NewRequest(http.MethodPost, "/", bytes.NewReader(body))
		req.Header.Set("Content-Encoding", "br")
		handler.ServeHTTP(httptest.NewRecorder(), req)
		return got, readErr
	}
	var respBody []byte
	tr := gzhttp.Transport(roundTripFunc(func(*http.Request) (*http.Response, error) {
		return &http.Response{
			StatusCode: http.StatusOK,
			Header:     http.Header{"Content-Encoding": {"br"}},
			Body:       io.NopCloser(bytes.NewReader(respBody)),
		}, nil
	}), gzhttp.TransportBrotliDecoder(newBrotliReader))
	response := func(body []byte) ([]byte, error) {
		respBody = body
		req, _ := http.NewRequest(http.MethodGet, "http://example.com/", nil)
		resp, err := tr.RoundTrip(req)
		if err != nil {
			return nil, err
		}
		defer resp.Body.Close()
		return io.ReadAll(resp.Body)
	}

	for _, c := range corruptStreams(t) {
		for _, path := range []struct {
			name string
			do   func([]byte) ([]byte, error)
		}{{"request", request}, {"response", response}} {
			t.Run(path.name+"/"+c.name, func(t *testing.T) {
				if _, err := path.do(c.data); err == nil {
					t.Error("no error")
				}
				b, err := path.do(valid)
				if err != nil || !bytes.Equal(b, js) {
					t.Errorf("valid stream after the corrupt one: %d bytes, %v", len(b), err)
				}
			})
		}
	}
}

type roundTripFunc func(*http.Request) (*http.Response, error)

func (f roundTripFunc) RoundTrip(r *http.Request) (*http.Response, error) { return f(r) }

var errClientGone = errors.New("client went away")

// failWriter is a ResponseWriter whose writes fail after n bytes, like a
// connection the client has closed.
type failWriter struct {
	h http.Header
	n int
}

func (f *failWriter) Header() http.Header { return f.h }
func (f *failWriter) WriteHeader(int)     {}
func (f *failWriter) Write(b []byte) (int, error) {
	if len(b) > f.n {
		n := f.n
		f.n = 0
		return n, errClientGone
	}
	f.n -= len(b)
	return len(b), nil
}

// An encoder that failed to write must work again once it is reused.
func TestWriteError(t *testing.T) {
	data := testPayload(t, "mixed")
	wrapper, err := gzhttp.NewWrapper(gzhttp.BrotliImplementation(brotliImpl))
	if err != nil {
		t.Fatal(err)
	}
	var writeErr error
	handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		writeErr = nil
		for b := data; len(b) > 0 && writeErr == nil; {
			n := min(len(b), 64<<10)
			_, writeErr = w.Write(b[:n])
			b = b[n:]
		}
	}))
	for range 5 {
		req := httptest.NewRequest(http.MethodGet, "/", nil)
		req.Header.Set("Accept-Encoding", "br")
		handler.ServeHTTP(&failWriter{h: http.Header{}, n: 1000}, req)
		if !errors.Is(writeErr, errClientGone) {
			t.Fatalf("handler write error: %v, want %v", writeErr, errClientGone)
		}

		rec := httptest.NewRecorder()
		handler.ServeHTTP(rec, req)
		if writeErr != nil {
			t.Fatal(writeErr)
		}
		got, err := io.ReadAll(brotli.NewReader(rec.Body))
		if err != nil || !bytes.Equal(got, data) {
			t.Fatalf("response after a failed one: %d bytes, %v", len(got), err)
		}
	}
}

// Encoders and decoders go back to their pools. A request that reuses both
// allocates about 80 KiB; a new decoder adds about 200 KiB, and a new level 4
// encoder about 2 MiB.
func TestPoolReuse(t *testing.T) {
	js := testPayload(t, "json")
	body := encode(t, js, brotli.WriterOptions{Quality: 4})
	handler := newRequestWrapper(t)(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		io.Copy(w, r.Body)
	}))
	echo := func() {
		req := httptest.NewRequest(http.MethodPost, "/", bytes.NewReader(body))
		req.Header.Set("Content-Encoding", "br")
		req.Header.Set("Accept-Encoding", "br")
		rec := httptest.NewRecorder()
		handler.ServeHTTP(rec, req)
		if ce := rec.Header().Get("Content-Encoding"); ce != "br" {
			t.Fatalf("Content-Encoding %q", ce)
		}
	}
	// A collection empties sync.Pools.
	defer debug.SetGCPercent(debug.SetGCPercent(-1))
	echo()
	const n = 40
	var reused int
	var ms runtime.MemStats
	for range n {
		runtime.ReadMemStats(&ms)
		before := ms.TotalAlloc
		echo()
		runtime.ReadMemStats(&ms)
		if ms.TotalAlloc-before < 150<<10 {
			reused++
		}
	}
	t.Logf("%d of %d requests reused both", reused, n)
	// Under -race, sync.Pool drops a quarter of the Puts and the scheduler moves
	// goroutines between Ps, so only about a third reuse both.
	if reused == 0 {
		t.Error("no request reused both encoder and decoder")
	}
}

// Requests and responses in parallel, both brotli, with pooled coders shared.
func TestConcurrent(t *testing.T) {
	bodies := testPayloads(t)[1:6] // Up to "json".
	srv := httptest.NewServer(newRequestWrapper(t)(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		io.Copy(w, r.Body)
	})))
	defer srv.Close()
	encoded := make([][]byte, len(bodies))
	for i, p := range bodies {
		encoded[i] = encode(t, p.data, brotli.WriterOptions{Quality: 4})
	}
	workers, rounds := 16, 20
	if testing.Short() {
		workers, rounds = 8, 5
	}
	var wg sync.WaitGroup
	for w := range workers {
		wg.Go(func() {
			for i := range rounds {
				k := (w + i) % len(bodies)
				req, _ := http.NewRequest(http.MethodPost, srv.URL, bytes.NewReader(encoded[k]))
				req.Header.Set("Content-Encoding", "br")
				resp, err := brClient.Do(req)
				if err != nil {
					t.Error(err)
					return
				}
				got, err := io.ReadAll(resp.Body)
				resp.Body.Close()
				if err != nil || !bytes.Equal(got, bodies[k].data) {
					t.Errorf("%s: %d bytes, %v", bodies[k].name, len(got), err)
					return
				}
			}
		})
	}
	wg.Wait()
}

// stallReader blocks in Read until release is closed, then returns err.
type stallReader struct {
	stalled, release chan struct{}
	err              error
}

func newStallReader(err error) *stallReader {
	return &stallReader{stalled: make(chan struct{}), release: make(chan struct{}), err: err}
}

func (s *stallReader) Read([]byte) (int, error) {
	select {
	case <-s.stalled:
	default:
		close(s.stalled)
	}
	<-s.release
	return 0, s.err
}

// A response body closed while a Read is blocked must not hand its decoder to
// the next response before that Read returns.
func TestCloseDuringRead(t *testing.T) {
	js := testPayload(t, "json")
	data := encode(t, js, brotli.WriterOptions{Quality: 4})
	half := len(data) / 2
	// The first body goes on after the stall, so its Read keeps decoding:
	// brotli.Reader does not change its state when the source fails.
	stallA, stallB := newStallReader(io.EOF), newStallReader(io.EOF)
	bodies := []io.Reader{
		io.MultiReader(bytes.NewReader(data[:half]), stallA, bytes.NewReader(data[half:])),
		io.MultiReader(bytes.NewReader(data[:half]), stallB, bytes.NewReader(data[half:])),
	}
	tr := gzhttp.Transport(roundTripFunc(func(*http.Request) (*http.Response, error) {
		body := bodies[0]
		bodies = bodies[1:]
		return &http.Response{
			StatusCode: http.StatusOK,
			Header:     http.Header{"Content-Encoding": {"br"}},
			Body:       io.NopCloser(body),
		}, nil
	}), gzhttp.TransportBrotliDecoder(newBrotliReader))
	get := func() (io.ReadCloser, chan []byte) {
		req, _ := http.NewRequest(http.MethodGet, "http://example.com/", nil)
		resp, err := tr.RoundTrip(req)
		if err != nil {
			t.Fatal(err)
		}
		got := make(chan []byte, 1)
		go func() {
			b, _ := io.ReadAll(resp.Body)
			got <- b
		}()
		return resp.Body, got
	}

	bodyA, gotA := get()
	<-stallA.stalled
	bodyA.Close()
	bodyB, gotB := get()
	<-stallB.stalled
	// Let the first Read return while the second response is mid-stream.
	close(stallA.release)
	<-gotA
	close(stallB.release)
	if got := <-gotB; !bytes.Equal(got, js) {
		t.Errorf("second response: got %d bytes, want %d", len(got), len(js))
	}
	bodyB.Close()
}

// bodyTransport returns a Transport that answers every request with the
// brotli body that *body holds.
func bodyTransport(body *[]byte) http.RoundTripper {
	return gzhttp.Transport(roundTripFunc(func(*http.Request) (*http.Response, error) {
		return &http.Response{
			StatusCode: http.StatusOK,
			Header:     http.Header{"Content-Encoding": {"br"}},
			Body:       io.NopCloser(bytes.NewReader(*body)),
		}, nil
	}), gzhttp.TransportBrotliDecoder(newBrotliReader))
}

func readResponse(tr http.RoundTripper, read func(io.Reader) ([]byte, error)) ([]byte, error) {
	req, _ := http.NewRequest(http.MethodGet, "http://example.com/", nil)
	resp, err := tr.RoundTrip(req)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	return read(resp.Body)
}

// FuzzRoundTrip compresses data through the wrapper, written in chunks and
// flushed as the fuzzer chooses, and decodes it with brotli and with
// gzhttp's Transport.
func FuzzRoundTrip(f *testing.F) {
	var wrappers [brotli.BestCompression + 1][2]func(http.Handler) http.HandlerFunc
	for level := range wrappers {
		for i, minSize := range []int{0, gzhttp.DefaultMinSize} {
			w, err := gzhttp.NewWrapper(
				gzhttp.BrotliImplementation(brotliImpl),
				gzhttp.BrotliCompressionLevel(level),
				gzhttp.MinSize(minSize),
				gzhttp.ContentTypeFilter(gzhttp.CompressAllContentTypeFilter),
			)
			if err != nil {
				f.Fatal(err)
			}
			wrappers[level][i] = w
		}
	}
	var body []byte
	tr := bodyTransport(&body)

	f.Add([]byte("hello"), uint8(4), uint16(0), uint8(0), false)
	f.Add(testPayload(f, "4K"), uint8(9), uint16(100), uint8(3), true)
	f.Add(testPayload(f, "json")[:20000], uint8(1), uint16(1000), uint8(1), false)
	f.Add(testPayload(f, "mixed")[len(testPayload(f, "json")):][:20000], uint8(0), uint16(4096), uint8(2), true)
	f.Fuzz(func(t *testing.T, data []byte, level uint8, chunk uint16, flushEvery uint8, defaultMinSize bool) {
		minIdx := 0
		if defaultMinSize {
			minIdx = 1
		}
		handler := wrappers[int(level)%len(wrappers)][minIdx](http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			for i, b := 0, data; len(b) > 0; i++ {
				n := len(b)
				if chunk > 0 {
					n = min(n, int(chunk))
				}
				w.Write(b[:n])
				b = b[n:]
				if flushEvery > 0 && i%int(flushEvery) == 0 {
					w.(http.Flusher).Flush()
				}
			}
		}))
		req := httptest.NewRequest(http.MethodGet, "/", nil)
		req.Header.Set("Accept-Encoding", "br")
		rec := httptest.NewRecorder()
		handler.ServeHTTP(rec, req)
		body = rec.Body.Bytes()

		if rec.Header().Get("Content-Encoding") != "br" {
			if !defaultMinSize && len(data) > 0 {
				t.Fatal("not compressed with MinSize(0)")
			}
			if !bytes.Equal(body, data) {
				t.Fatalf("uncompressed body: got %d bytes, want %d", len(body), len(data))
			}
			return
		}
		got, err := io.ReadAll(brotli.NewReader(bytes.NewReader(body)))
		if err != nil || !bytes.Equal(got, data) {
			t.Fatalf("brotli decode: %d bytes, want %d, %v", len(got), len(data), err)
		}
		got, err = readResponse(tr, io.ReadAll)
		if err != nil || !bytes.Equal(got, data) {
			t.Fatalf("Transport decode: %d bytes, want %d, %v", len(got), len(data), err)
		}
	})
}

// FuzzDecode feeds arbitrary bytes to gzhttp's brotli request and response
// decoding, which must give what a new decoder gives on its own, even after
// pooled decoders have seen corrupt streams.
func FuzzDecode(f *testing.F) {
	// A few bytes can decode to many MiB.
	read := func(r io.Reader) ([]byte, error) { return io.ReadAll(io.LimitReader(r, 1<<20)) }
	for _, opts := range []brotli.WriterOptions{{Quality: 0}, {Quality: 4}, {Quality: 11}, {Quality: 5, LGWin: 10}, {Quality: 5, LGWin: 24}} {
		f.Add(encode(f, testPayload(f, "4K"), opts))
	}
	f.Add(encode(f, nil, brotli.WriterOptions{}))
	for _, c := range corruptStreams(f) {
		if len(c.data) <= 1<<16 {
			f.Add(c.data)
		}
	}

	var got []byte
	var readErr error
	handler := newRequestWrapper(f)(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		got, readErr = read(r.Body)
	}))
	var body []byte
	tr := bodyTransport(&body)
	f.Fuzz(func(t *testing.T, data []byte) {
		want, wantErr := read(brotli.NewReader(bytes.NewReader(data)))
		check := func(path string, got []byte, err error) {
			if fmt.Sprint(err) != fmt.Sprint(wantErr) || !bytes.Equal(got, want) {
				t.Errorf("%s: got %d bytes, %v; want %d bytes, %v", path, len(got), err, len(want), wantErr)
			}
		}
		req := httptest.NewRequest(http.MethodPost, "/", bytes.NewReader(data))
		req.Header.Set("Content-Encoding", "br")
		handler.ServeHTTP(httptest.NewRecorder(), req)
		check("request", got, readErr)

		body = data
		g, err := readResponse(tr, read)
		check("response", g, err)
	})
}
