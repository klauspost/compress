// Copyright (c) 2021 Klaus Post. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package gzhttp

import (
	"bytes"
	"errors"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"runtime"
	"strconv"
	"testing"

	"github.com/klauspost/compress/gzip"
	"github.com/klauspost/compress/zstd"
)

func TestTransport(t *testing.T) {
	bin, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		t.Fatal(err)
	}

	server := httptest.NewServer(newTestHandler(bin))

	c := http.Client{Transport: Transport(http.DefaultTransport)}
	resp, err := c.Get(server.URL)
	if err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, bin) {
		t.Errorf("data mismatch")
	}
}

func TestTransportReuseRequest(t *testing.T) {
	payload := bytes.Repeat([]byte("reusable request body"), 100)
	for _, useZstd := range []bool{false, true} {
		name := "gzip"
		if useZstd {
			name = "zstd"
		}
		t.Run(name, func(t *testing.T) {
			server := httptest.NewServer(newTestHandler(payload))
			defer server.Close()
			client := http.Client{Transport: Transport(http.DefaultTransport, TransportEnableZstd(useZstd))}
			req, err := http.NewRequest(http.MethodGet, server.URL, nil)
			if err != nil {
				t.Fatal(err)
			}
			req.Header.Set("X-Custom", "preserved")
			for attempt := range 2 {
				resp, err := client.Do(req)
				if err != nil {
					t.Fatal(err)
				}
				body, readErr := io.ReadAll(resp.Body)
				closeErr := resp.Body.Close()
				if readErr != nil || closeErr != nil {
					t.Fatalf("attempt %d: read error %v, close error %v", attempt, readErr, closeErr)
				}
				if !bytes.Equal(body, payload) {
					t.Errorf("attempt %d: response was not decompressed", attempt)
				}
				if !resp.Uncompressed {
					t.Errorf("attempt %d: response is not marked Uncompressed", attempt)
				}
				if got := req.Header.Get("Accept-Encoding"); got != "" {
					t.Errorf("attempt %d: request Accept-Encoding changed to %q", attempt, got)
				}
				if got := req.Header.Get("X-Custom"); got != "preserved" {
					t.Errorf("attempt %d: request X-Custom changed to %q", attempt, got)
				}
			}
		})
	}
}

func TestTransportStackedContentEncoding(t *testing.T) {
	plain := []byte("stacked response")
	gz := gzipStrLevel(plain, gzip.BestSpeed)
	gzZstd := zstdEncode(t, gz)
	gzGz := gzipStrLevel(gz, gzip.BestSpeed)
	gz3 := gzipStrLevel(gzGz, gzip.BestSpeed)
	gz4 := gzipStrLevel(gz3, gzip.BestSpeed)
	gz5Zstd := zstdEncode(t, gzipStrLevel(gz4, gzip.BestSpeed))

	tr := Transport(http.DefaultTransport)
	noZstd := Transport(http.DefaultTransport, TransportEnableZstd(false))
	noEncodings := Transport(http.DefaultTransport, TransportEnableZstd(false), TransportEnableGzip(false))
	// The outer transport has already set Accept-Encoding on the request.
	chain := Transport(Transport(http.DefaultTransport, TransportAlwaysDecompress(true)))
	for _, tt := range []struct {
		name        string
		transport   http.RoundTripper
		codings     []string
		wire        []byte
		wantBody    []byte
		wantCodings []string
	}{
		{"combined", tr, []string{"gzip, zstd"}, gzZstd, gz, []string{"gzip"}},
		{"split", tr, []string{"gzip", "zstd"}, gzZstd, gz, []string{"gzip"}},
		{"repeated", tr, []string{"gzip", "gzip"}, gzGz, gz, []string{"gzip"}},
		{"mixed", tr, []string{"gzip", "gzip, Zstd"}, zstdEncode(t, gzGz), gzGz, []string{"gzip, gzip"}},
		{"leading empty", tr, []string{",,gzip"}, gz, plain, nil},
		{"trailing empty", tr, []string{"gzip", "zstd, "}, gzZstd, gz, []string{"gzip"}},
		{"empty between", tr, []string{"gzip, \t,", "gzip, zstd"}, zstdEncode(t, gzGz), gzGz, []string{"gzip, gzip"}},
		{"disabled", noZstd, []string{"gzip", "zstd"}, gzZstd, gzZstd, []string{"gzip", "zstd"}},
		{"no encodings", noEncodings, []string{"gzip", "gzip"}, gzGz, gzGz, []string{"gzip", "gzip"}},
		{"no encodings over limit", noEncodings, []string{"gzip", "gzip, gzip, gzip, gzip, zstd"}, gz5Zstd, gz5Zstd, []string{"gzip", "gzip, gzip, gzip, gzip, zstd"}},
		{"chained", chain, []string{"gzip", "zstd"}, gzZstd, plain, nil},
		{"five codings", tr, []string{"gzip, gzip, gzip", "gzip, zstd"}, zstdEncode(t, gz4), gz4, []string{"gzip, gzip, gzip, gzip"}},
		{"five with empty", chain, []string{"gzip, gzip, , gzip", "gzip, zstd"}, zstdEncode(t, gz4), gz3, []string{"gzip, gzip, gzip"}},
		{"six codings", chain, []string{"gzip, gzip, gzip", "gzip, gzip, zstd"}, gz5Zstd, gz5Zstd, []string{"gzip, gzip, gzip", "gzip, gzip, zstd"}},
	} {
		t.Run(tt.name, func(t *testing.T) {
			length := strconv.Itoa(len(tt.wire))
			server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				for _, coding := range tt.codings {
					w.Header().Add("Content-Encoding", coding)
				}
				w.Header().Set("Content-Length", length)
				w.Write(tt.wire)
			}))
			defer server.Close()

			client := http.Client{Transport: tt.transport}
			resp, err := client.Get(server.URL)
			if err != nil {
				t.Fatal(err)
			}
			defer resp.Body.Close()
			body, err := io.ReadAll(resp.Body)
			if err != nil {
				t.Fatal(err)
			}
			assertEqual(t, tt.wantBody, body)
			assertEqual(t, tt.wantCodings, resp.Header.Values("Content-Encoding"))
			if bytes.Equal(tt.wire, tt.wantBody) {
				assertEqual(t, length, resp.Header.Get("Content-Length"))
				assertEqual(t, int64(len(tt.wire)), resp.ContentLength)
			} else {
				assertEqual(t, "", resp.Header.Get("Content-Length"))
				assertEqual(t, int64(-1), resp.ContentLength)
			}
			assertEqual(t, len(tt.wantCodings) == 0, resp.Uncompressed)
		})
	}
}

func TestTransportStackedNoBody(t *testing.T) {
	for _, outer := range []string{"gzip", "zstd", "br"} {
		t.Run(outer, func(t *testing.T) {
			server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.Header().Set("Content-Encoding", "br, "+outer)
				w.WriteHeader(http.StatusNotModified)
			}))
			defer server.Close()

			br := TransportBrotliDecoder(func(io.Reader) (io.ReadCloser, error) {
				return nil, errors.New("unexpected brotli decoder for an empty response")
			})
			inner := Transport(http.DefaultTransport, TransportAlwaysDecompress(true), br)
			client := http.Client{Transport: Transport(inner, br)}
			resp, err := client.Get(server.URL)
			if err != nil {
				t.Fatal(err)
			}
			defer resp.Body.Close()
			if _, err := resp.Body.Read(make([]byte, 1)); err != io.EOF {
				t.Fatalf("read body: got %v, want EOF", err)
			}
			if resp.Body != http.NoBody {
				t.Errorf("expected http.NoBody, got %T", resp.Body)
			}
			assertEqual(t, "", resp.Header.Get("Content-Encoding"))
			assertEqual(t, true, resp.Uncompressed)
		})
	}
}

func TestTransportForced(t *testing.T) {
	raw, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		t.Fatal(err)
	}

	var buf bytes.Buffer
	zw := gzip.NewWriter(&buf)
	zw.Write(raw)
	zw.Close()
	bin := buf.Bytes()

	server := httptest.NewServer(newTestHandler(bin))

	c := http.Client{Transport: Transport(http.DefaultTransport)}
	resp, err := c.Get(server.URL + "/gzipped")
	if err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, raw) {
		t.Errorf("data mismatch")
	}
}

func TestTransportForcedDisabled(t *testing.T) {
	raw, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		t.Fatal(err)
	}

	var buf bytes.Buffer
	zw := gzip.NewWriter(&buf)
	zw.Write(raw)
	zw.Close()
	bin := buf.Bytes()

	server := httptest.NewServer(newTestHandler(bin))
	c := http.Client{Transport: Transport(http.DefaultTransport, TransportEnableGzip(false))}
	resp, err := c.Get(server.URL + "/gzipped")
	if err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(bin, got) {
		t.Errorf("data mismatch")
	}
}

func TestTransportZstd(t *testing.T) {
	bin, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		t.Fatal(err)
	}
	enc, _ := zstd.NewWriter(nil)
	defer enc.Close()
	zsBin := enc.EncodeAll(bin, nil)
	server := httptest.NewServer(newTestHandler(zsBin))

	c := http.Client{Transport: Transport(http.DefaultTransport)}
	resp, err := c.Get(server.URL + "/zstd")
	if err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, bin) {
		t.Errorf("data mismatch")
	}
}

// TransportBrotliDecoder adds br to the codings requested and decodes br
// responses.
func TestTransportBrotli(t *testing.T) {
	bin, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		t.Fatal(err)
	}
	wrapper, err := NewWrapper(BrotliImplementation(testBrotli), EncodingPreference(EncodingBrotli))
	if err != nil {
		t.Fatal(err)
	}
	var gotAE, gotCE string
	gz := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write(bin)
	}))
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		gotAE = r.Header.Get("Accept-Encoding")
		gz.ServeHTTP(w, r)
		gotCE = w.Header().Get("Content-Encoding")
	}))
	defer server.Close()

	brDec := TransportBrotliDecoder(newTestBrotliReader)
	for _, tc := range []struct {
		name           string
		opts           []transportOption
		wantAE, wantCE string
	}{
		{"no decoder", nil, "zstd,gzip", "zstd"},
		{"decoder", []transportOption{brDec}, "zstd,br,gzip", "br"},
		{"decoder only", []transportOption{brDec, TransportEnableZstd(false), TransportEnableGzip(false)}, "br", "br"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c := http.Client{Transport: Transport(http.DefaultTransport, tc.opts...)}
			resp, err := c.Get(server.URL)
			if err != nil {
				t.Fatal(err)
			}
			got, err := io.ReadAll(resp.Body)
			if err != nil {
				t.Fatal(err)
			}
			// The decoder is released at EOF, before Close.
			assertEqual(t, int32(0), testBrotliReaders.Load())
			resp.Body.Close()
			assertEqual(t, tc.wantAE, gotAE)
			assertEqual(t, tc.wantCE, gotCE)
			assertEqual(t, true, resp.Uncompressed)
			assertEqual(t, "", resp.Header.Get("Content-Encoding"))
			if !bytes.Equal(got, bin) {
				t.Errorf("data mismatch")
			}
		})
	}
}

// How Transport handles brotli responses: decoded ones lose their
// Content-Encoding and Content-Length, errors stick, a body that net/http
// made http.NoBody reads as empty, and without a decoder br passes through.
func TestTransportBrotliResponses(t *testing.T) {
	errDecoder := errors.New("decoder failed")
	var opened int
	failing := func(io.Reader) (io.ReadCloser, error) {
		opened++
		return nil, errDecoder
	}
	encoded := testBrotliEncode(t, testBody)
	for _, tc := range []struct {
		name     string
		opts     []transportOption
		body     io.ReadCloser
		want     []byte
		wantErr  error
		wantCE   string
		wantOpen int
	}{
		{"decoded", []transportOption{TransportBrotliDecoder(newTestBrotliReader)}, io.NopCloser(bytes.NewReader(encoded)), testBody, nil, "", 0},
		{"no body", []transportOption{TransportBrotliDecoder(newTestBrotliReader)}, http.NoBody, nil, nil, "", 0},
		{"decoder error", []transportOption{TransportBrotliDecoder(failing)}, io.NopCloser(bytes.NewReader(encoded)), nil, errDecoder, "", 1},
		{"no decoder", []transportOption{TransportAlwaysDecompress(true)}, io.NopCloser(bytes.NewReader(encoded)), encoded, nil, "br", 0},
	} {
		t.Run(tc.name, func(t *testing.T) {
			opened = 0
			tr := Transport(roundTripFunc(func(*http.Request) (*http.Response, error) {
				return &http.Response{
					StatusCode:    http.StatusOK,
					Header:        http.Header{"Content-Encoding": {"br"}, "Content-Length": {"123"}},
					ContentLength: 123,
					Body:          tc.body,
				}, nil
			}), tc.opts...)
			req, _ := http.NewRequest(http.MethodGet, "http://example.com/", nil)
			resp, err := tr.RoundTrip(req)
			if err != nil {
				t.Fatal(err)
			}
			got, err := io.ReadAll(resp.Body)
			if !errors.Is(err, tc.wantErr) {
				t.Fatalf("got error %v, want %v", err, tc.wantErr)
			}
			// The error or EOF sticks without opening another decoder.
			wantNext := err
			if wantNext == nil {
				wantNext = io.EOF
			}
			if _, err := resp.Body.Read(make([]byte, 1)); err != wantNext {
				t.Errorf("next Read: got %v, want %v", err, wantNext)
			}
			resp.Body.Close()
			if !bytes.Equal(got, tc.want) {
				t.Errorf("got %d bytes, want %d", len(got), len(tc.want))
			}
			assertEqual(t, tc.wantCE, resp.Header.Get("Content-Encoding"))
			assertEqual(t, tc.wantOpen, opened)
			assertEqual(t, int32(0), testBrotliReaders.Load())
			if tc.wantCE == "" {
				assertEqual(t, "", resp.Header.Get("Content-Length"))
				assertEqual(t, int64(-1), resp.ContentLength)
			}
		})
	}
}

// Responses are decoded with the 8 MiB window limit RFC 9659 sets for zstd.
func TestTransportZstdWindow(t *testing.T) {
	// The encoder shrinks the window of a small frame, so use one larger than a block.
	bin := bytes.Repeat([]byte("abcdefgh"), 1<<20/8)
	for _, tc := range []struct {
		window  int
		opts    []transportOption
		wantErr error
	}{
		{8 << 20, nil, nil},
		{16 << 20, nil, zstd.ErrWindowSizeExceeded},
		{16 << 20, []transportOption{TransportZstdDecoderOptions(zstd.WithDecoderMaxWindow(16 << 20))}, nil},
	} {
		var buf bytes.Buffer
		enc, err := zstd.NewWriter(&buf, zstd.WithWindowSize(tc.window))
		if err != nil {
			t.Fatal(err)
		}
		if _, err := enc.Write(bin); err != nil {
			t.Fatal(err)
		}
		if err := enc.Close(); err != nil {
			t.Fatal(err)
		}
		server := httptest.NewServer(newTestHandler(buf.Bytes()))
		c := http.Client{Transport: Transport(http.DefaultTransport, tc.opts...)}
		resp, err := c.Get(server.URL + "/zstd")
		if err != nil {
			t.Fatal(err)
		}
		got, err := io.ReadAll(resp.Body)
		resp.Body.Close()
		server.Close()
		if !errors.Is(err, tc.wantErr) {
			t.Fatalf("window %d: got error %v, want %v", tc.window, err, tc.wantErr)
		}
		if tc.wantErr == nil && !bytes.Equal(got, bin) {
			t.Errorf("window %d: data mismatch", tc.window)
		}
	}
}

func TestTransportZstdDecoderOptionsInvalid(t *testing.T) {
	defer func() {
		if recover() == nil {
			t.Error("invalid decoder options did not panic")
		}
	}()
	TransportZstdDecoderOptions(zstd.WithDecoderMaxWindow(1))
}

func TestTransportInvalid(t *testing.T) {
	bin, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		t.Fatal(err)
	}

	server := httptest.NewServer(newTestHandler(bin))

	c := http.Client{Transport: Transport(http.DefaultTransport)}
	// Serves json as gzipped...
	resp, err := c.Get(server.URL + "/gzipped")
	if err != nil {
		t.Fatal(err)
	}
	_, err = io.ReadAll(resp.Body)
	if err == nil {
		t.Fatal("expected error, got nil")
	}
}

func TestTransportZstdDisabled(t *testing.T) {
	raw, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		t.Fatal(err)
	}

	enc, _ := zstd.NewWriter(nil)
	defer enc.Close()
	zsBin := enc.EncodeAll(raw, nil)

	server := httptest.NewServer(newTestHandler(zsBin))
	c := http.Client{Transport: Transport(http.DefaultTransport, TransportEnableZstd(false))}
	resp, err := c.Get(server.URL + "/zstd")
	if err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(zsBin, got) {
		t.Errorf("data mismatch")
	}
}

func TestTransportZstdInvalid(t *testing.T) {
	bin, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		t.Fatal(err)
	}
	// Do not encode...
	server := httptest.NewServer(newTestHandler(bin))

	c := http.Client{Transport: Transport(http.DefaultTransport)}
	resp, err := c.Get(server.URL + "/zstd")
	if err != nil {
		t.Fatal(err)
	}
	_, err = io.ReadAll(resp.Body)
	if err == nil {
		t.Fatal("expected error, got nil")
	}
	t.Log("expected error:", err)
}

func TestDefaultTransport(t *testing.T) {
	bin, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		t.Fatal(err)
	}

	server := httptest.NewServer(newTestHandler(bin))

	// Not wrapped...
	c := http.Client{Transport: http.DefaultTransport}
	resp, err := c.Get(server.URL)
	if err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, bin) {
		t.Errorf("data mismatch")
	}
}

func TestTransportCustomEval(t *testing.T) {
	bin, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		t.Fatal(err)
	}

	server := httptest.NewServer(newTestHandler(bin))
	calledWith := ""
	c := http.Client{Transport: Transport(http.DefaultTransport, TransportEnableZstd(false), TransportCustomEval(func(h http.Header) bool {
		calledWith = h.Get("Content-Encoding")
		return true
	}))}
	resp, err := c.Get(server.URL)
	if err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, bin) {
		t.Errorf("data mismatch")
	}
	if calledWith != "gzip" {
		t.Fatalf("Expected encoding %q, got %q", "gzip", calledWith)
	}
	// Test returning false - now with zstd enabled on client, server prefers zstd
	c = http.Client{Transport: Transport(http.DefaultTransport, TransportCustomEval(func(h http.Header) bool {
		calledWith = h.Get("Content-Encoding")
		return false
	}))}
	resp, err = c.Get(server.URL)
	if err != nil {
		t.Fatal(err)
	}
	// Check we got the compressed data (zstd is now preferred by default)
	gotCE := resp.Header.Get("Content-Encoding")
	if gotCE != "zstd" {
		t.Fatalf("Expected encoding %q, got %q", "zstd", gotCE)
	}
	if calledWith != "zstd" {
		t.Fatalf("Expected encoding %q, got %q", "zstd", calledWith)
	}
}

func TestTransportTransportAlwaysDecompress(t *testing.T) {
	bin, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		t.Fatal(err)
	}

	// We will serve the data as zstd+gzip, but the client will not request it.
	server := httptest.NewServer(newTestHandler(bin))
	c := http.Client{Transport: Transport(http.DefaultTransport, TransportEnableZstd(false), TransportEnableGzip(false), TransportAlwaysDecompress(true))}
	resp, err := c.Get(server.URL + "/zstd/do")
	if err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, bin) {
		t.Errorf("data mismatch")
	}
	resp.Body.Close()

	resp, err = c.Get(server.URL + "/gzip/do")
	if err != nil {
		t.Fatal(err)
	}
	got, err = io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, bin) {
		t.Errorf("data mismatch")
	}
	resp.Body.Close()

	// We will serve the data as zstd+gzip, but the client will not request it.
	// With TransportAlwaysDecompress(false) it should not be decompressed.
	c = http.Client{Transport: Transport(http.DefaultTransport, TransportEnableZstd(false), TransportEnableGzip(false), TransportAlwaysDecompress(false))}
	resp, err = c.Get(server.URL + "/zstd/do")
	if err != nil {
		t.Fatal(err)
	}
	got, err = io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	if bytes.Equal(got, bin) {
		t.Errorf("data matches")
	}
	resp.Body.Close()

	resp, err = c.Get(server.URL + "/gzip/do")
	if err != nil {
		t.Fatal(err)
	}
	got, err = io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, bin) {
		t.Errorf("data matches")
	}
	resp.Body.Close()
}

type roundTripFunc func(*http.Request) (*http.Response, error)

func (f roundTripFunc) RoundTrip(req *http.Request) (*http.Response, error) { return f(req) }

type nopReadWriteCloser struct {
	bytes.Buffer
}

func (*nopReadWriteCloser) Close() error { return nil }

func TestTransportWritableBody(t *testing.T) {
	for _, tt := range []struct {
		name     string
		encoding string
		always   bool
		custom   bool
	}{
		{name: "gzip", encoding: "gzip"},
		{name: "zstd", encoding: "zstd"},
		{name: "always-decompress", encoding: "gzip", always: true},
		{name: "custom-eval", encoding: "gzip", custom: true},
	} {
		t.Run(tt.name, func(t *testing.T) {
			req := httptest.NewRequest(http.MethodGet, "http://example.org", nil)
			body := &nopReadWriteCloser{}
			parent := roundTripFunc(func(*http.Request) (*http.Response, error) {
				return &http.Response{
					StatusCode: http.StatusSwitchingProtocols,
					Header:     http.Header{"Content-Encoding": {tt.encoding}},
					Body:       body,
				}, nil
			})
			var opts []transportOption
			if tt.always {
				opts = append(opts, TransportAlwaysDecompress(true))
			}
			var evalCalled bool
			if tt.custom {
				opts = append(opts, TransportCustomEval(func(http.Header) bool {
					evalCalled = true
					return true
				}))
			}
			resp, err := Transport(parent, opts...).RoundTrip(req)
			if err != nil {
				t.Fatal(err)
			}
			defer resp.Body.Close()
			if tt.custom && !evalCalled {
				t.Errorf("TransportCustomEval callback was not invoked")
			}
			if resp.Uncompressed || resp.Header.Get("Content-Encoding") != tt.encoding || resp.Body != body {
				t.Errorf("writable body was wrapped: Uncompressed=%v, Content-Encoding=%q, sameBody=%v",
					resp.Uncompressed, resp.Header.Get("Content-Encoding"), resp.Body == body)
			}
			if _, ok := resp.Body.(io.ReadWriteCloser); !ok {
				t.Errorf("response body lost io.ReadWriteCloser")
			}
		})
	}

	t.Run("http1-101-upgrade", func(t *testing.T) {
		serverDone := make(chan struct{})
		server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			defer close(serverDone)
			hj, ok := w.(http.Hijacker)
			if !ok {
				t.Errorf("ResponseWriter does not implement http.Hijacker")
				return
			}
			conn, rw, err := hj.Hijack()
			if err != nil {
				t.Errorf("Hijack: %v", err)
				return
			}
			defer conn.Close()
			_, err = rw.WriteString("HTTP/1.1 101 Switching Protocols\r\n" +
				"Connection: Upgrade\r\n" +
				"Upgrade: echo\r\n" +
				"Content-Encoding: gzip\r\n\r\n")
			if err != nil {
				return
			}
			if err := rw.Flush(); err != nil {
				return
			}
			buf := make([]byte, 4)
			if _, err := io.ReadFull(rw, buf); err != nil {
				return
			}
			_, _ = conn.Write(buf)
		}))
		defer server.Close()

		tr := &http.Transport{}
		defer tr.CloseIdleConnections()
		req, err := http.NewRequest(http.MethodGet, server.URL, nil)
		if err != nil {
			t.Fatal(err)
		}
		req.Header.Set("Connection", "Upgrade")
		req.Header.Set("Upgrade", "echo")

		resp, err := Transport(tr).RoundTrip(req)
		if err != nil {
			t.Fatal(err)
		}
		defer func() {
			resp.Body.Close()
			<-serverDone
		}()
		if resp.StatusCode != http.StatusSwitchingProtocols {
			t.Fatalf("got status %d, want 101", resp.StatusCode)
		}
		rwc, ok := resp.Body.(io.ReadWriteCloser)
		if !ok {
			t.Fatalf("resp.Body (%T) does not implement io.ReadWriteCloser", resp.Body)
		}
		if resp.Uncompressed {
			t.Errorf("101 response marked Uncompressed")
		}
		if _, err := rwc.Write([]byte("ping")); err != nil {
			t.Fatalf("write upgraded body: %v", err)
		}
		got := make([]byte, 4)
		if _, err := io.ReadFull(rwc, got); err != nil {
			t.Fatalf("read upgraded body: %v", err)
		}
		if string(got) != "ping" {
			t.Errorf("got %q, want %q", got, "ping")
		}
	})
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

// TestTransportCloseDuringRead closes a response body while a Read is blocked
// on it, as net/http allows, and checks that the decoder that Read is using
// is not handed to the next response before the Read returns.
func TestTransportCloseDuringRead(t *testing.T) {
	bin, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		t.Fatal(err)
	}
	var gzBuf bytes.Buffer
	gz := gzip.NewWriter(&gzBuf)
	gz.Write(bin)
	gz.Close()
	enc, _ := zstd.NewWriter(nil)
	defer enc.Close()

	for _, test := range []struct {
		encoding string
		data     []byte
	}{
		{encoding: "gzip", data: gzBuf.Bytes()},
		{encoding: "zstd", data: enc.EncodeAll(bin, nil)},
		{encoding: "br", data: testBrotliEncode(t, bin)},
	} {
		t.Run(test.encoding, func(t *testing.T) {
			half := len(test.data) / 2
			// The first body fails once released, like a closed connection.
			// The second stalls half-way, then completes.
			stallA, stallB := newStallReader(io.ErrClosedPipe), newStallReader(io.EOF)
			bodies := []io.Reader{
				io.MultiReader(bytes.NewReader(test.data[:half]), stallA),
				io.MultiReader(bytes.NewReader(test.data[:half]), stallB, bytes.NewReader(test.data[half:])),
			}
			tr := Transport(roundTripFunc(func(req *http.Request) (*http.Response, error) {
				body := bodies[0]
				bodies = bodies[1:]
				return &http.Response{
					StatusCode: http.StatusOK,
					Header:     http.Header{"Content-Encoding": {test.encoding}},
					Body:       io.NopCloser(body),
				}, nil
			}), TransportBrotliDecoder(newTestBrotliReader))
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
			if got := <-gotB; !bytes.Equal(got, bin) {
				t.Errorf("second response: got %d bytes, want %d", len(got), len(bin))
			}
			bodyB.Close()
			// The first decoder is released once its Read returns.
			assertEqual(t, int32(0), testBrotliReaders.Load())
		})
	}
}

func BenchmarkTransport(b *testing.B) {
	raw, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		b.Fatal(err)
	}
	sz := int64(len(raw))
	var buf bytes.Buffer
	zw := gzip.NewWriter(&buf)
	zw.Write(raw)
	zw.Close()
	bin := buf.Bytes()
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		r.Body.Close()
		w.Header().Set("Content-Encoding", "gzip")
		w.WriteHeader(http.StatusOK)
		w.Write(bin)
	}))
	enc, _ := zstd.NewWriter(nil, zstd.WithWindowSize(128<<10), zstd.WithEncoderLevel(zstd.SpeedBestCompression))
	defer enc.Close()
	zsBin := enc.EncodeAll(raw, nil)
	serverZstd := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		r.Body.Close()
		w.Header().Set("Content-Encoding", "zstd")
		w.WriteHeader(http.StatusOK)
		w.Write(zsBin)
	}))
	b.Run("gzhttp", func(b *testing.B) {
		c := http.Client{Transport: Transport(http.DefaultTransport)}

		b.SetBytes(int64(sz))
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			resp, err := c.Get(server.URL + "/gzipped")
			if err != nil {
				b.Fatal(err)
			}
			n, err := io.Copy(io.Discard, resp.Body)
			if err != nil {
				b.Fatal(err)
			}
			if n != sz {
				b.Fatalf("size mismatch: want %d, got %d", sz, n)
			}
			resp.Body.Close()
		}
		b.ReportMetric(100*float64(len(bin))/float64(len(raw)), "pct")
	})
	b.Run("stdlib", func(b *testing.B) {
		c := http.Client{Transport: http.DefaultTransport}
		b.SetBytes(int64(sz))
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			resp, err := c.Get(server.URL + "/gzipped")
			if err != nil {
				b.Fatal(err)
			}
			n, err := io.Copy(io.Discard, resp.Body)
			if err != nil {
				b.Fatal(err)
			}
			if n != sz {
				b.Fatalf("size mismatch: want %d, got %d", sz, n)
			}
			resp.Body.Close()
		}
		b.ReportMetric(100*float64(len(bin))/float64(len(raw)), "pct")
	})
	b.Run("zstd", func(b *testing.B) {
		c := http.Client{Transport: Transport(http.DefaultTransport)}

		b.SetBytes(int64(sz))
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			resp, err := c.Get(serverZstd.URL + "/zstd")
			if err != nil {
				b.Fatal(err)
			}
			n, err := io.Copy(io.Discard, resp.Body)
			if err != nil {
				b.Fatal(err)
			}
			if n != sz {
				b.Fatalf("size mismatch: want %d, got %d", sz, n)
			}
			resp.Body.Close()
		}
		b.ReportMetric(100*float64(len(zsBin))/float64(len(raw)), "pct")
	})
	b.Run("gzhttp-par", func(b *testing.B) {
		c := http.Client{
			Transport: Transport(&http.Transport{
				MaxConnsPerHost:     runtime.GOMAXPROCS(0),
				MaxIdleConnsPerHost: runtime.GOMAXPROCS(0),
			}),
		}

		b.SetBytes(int64(sz))
		b.ReportAllocs()
		b.ResetTimer()
		b.RunParallel(func(pb *testing.PB) {
			for pb.Next() {
				resp, err := c.Get(server.URL + "/gzipped")
				if err != nil {
					b.Fatal(err)
				}
				n, err := io.Copy(io.Discard, resp.Body)
				if err != nil {
					b.Fatal(err)
				}
				if n != sz {
					b.Fatalf("size mismatch: want %d, got %d", sz, n)
				}
				resp.Body.Close()
			}
		})
		b.ReportMetric(100*float64(len(bin))/float64(len(raw)), "pct")
	})
	b.Run("stdlib-par", func(b *testing.B) {
		c := http.Client{Transport: &http.Transport{
			MaxConnsPerHost:     runtime.GOMAXPROCS(0),
			MaxIdleConnsPerHost: runtime.GOMAXPROCS(0),
		}}
		b.SetBytes(int64(sz))
		b.ReportAllocs()
		b.ResetTimer()
		b.RunParallel(func(pb *testing.PB) {
			for pb.Next() {
				resp, err := c.Get(server.URL + "/gzipped")
				if err != nil {
					b.Fatal(err)
				}
				n, err := io.Copy(io.Discard, resp.Body)
				if err != nil {
					b.Fatal(err)
				}
				if n != sz {
					b.Fatalf("size mismatch: want %d, got %d", sz, n)
				}
				resp.Body.Close()
			}
		})
		b.ReportMetric(100*float64(len(bin))/float64(len(raw)), "pct")
	})
	b.Run("zstd-par", func(b *testing.B) {
		c := http.Client{
			Transport: Transport(&http.Transport{
				MaxConnsPerHost:     runtime.GOMAXPROCS(0),
				MaxIdleConnsPerHost: runtime.GOMAXPROCS(0),
			}),
		}

		b.SetBytes(int64(sz))
		b.ReportAllocs()
		b.ResetTimer()
		b.RunParallel(func(pb *testing.PB) {
			for pb.Next() {
				resp, err := c.Get(serverZstd.URL + "/zstd")
				if err != nil {
					b.Fatal(err)
				}
				n, err := io.Copy(io.Discard, resp.Body)
				if err != nil {
					b.Fatal(err)
				}
				if n != sz {
					b.Fatalf("size mismatch: want %d, got %d", sz, n)
				}
				resp.Body.Close()
			}
		})
		b.ReportMetric(100*float64(len(zsBin))/float64(len(raw)), "pct")
	})
}
