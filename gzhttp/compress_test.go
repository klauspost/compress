package gzhttp

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"math/rand"
	"net"
	"net/http"
	"net/http/httptest"
	"net/http/httptrace"
	"net/textproto"
	"net/url"
	"os"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/klauspost/compress/flate"
	"github.com/klauspost/compress/gzhttp/writer"
	"github.com/klauspost/compress/gzip"
	"github.com/klauspost/compress/zstd"
)

var (
	smallTestBody = []byte("aaabbcaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbc")
	testBody      = []byte("aaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbccc aaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbccc aaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbccc aaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbccc aaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbccc aaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbccc aaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbcccaaabbbccc")
)

func TestParseEncodings(t *testing.T) {
	examples := map[string]codings{

		// Examples from RFC 2616
		"compress, gzip":                     {"compress": 1.0, "gzip": 1.0},
		",,,,":                               {},
		"":                                   {},
		"*":                                  {"*": 1.0},
		"compress;q=0.5, gzip;q=1.0":         {"compress": 0.5, "gzip": 1.0},
		"gzip;q=1.0, identity; q=0.5, *;q=0": {"gzip": 1.0, "identity": 0.5, "*": 0.0},

		// More random stuff
		"AAA;q=1":     {"aaa": 1.0},
		"BBB ; q = 2": {"bbb": 1.0},

		"gzip;q=0.5;level=6":     {"gzip": 0.5},
		"gzip;q=0.3;level=6;x=y": {"gzip": 0.3},

		"gzip;Q=0.5":     {"gzip": 0.5},
		"GZIP;Q=0.7":     {"gzip": 0.7},
		"gzip;Q=0.4;x=y": {"gzip": 0.4},
	}

	for eg, exp := range examples {
		t.Run(eg, func(t *testing.T) {
			act, _ := parseEncodings(eg)
			assertEqual(t, exp, act)
			gz := parseEncodingGzip(eg)
			assertEqual(t, exp["gzip"], gz)
		})
	}
}

func TestMustNewGzipHandler(t *testing.T) {
	// This just exists to provide something for GzipHandler to wrap.
	handler := newTestHandler(testBody)

	// requests without accept-encoding are passed along as-is

	req1, _ := http.NewRequest("GET", "/whatever", nil)
	resp1 := httptest.NewRecorder()
	handler.ServeHTTP(resp1, req1)
	res1 := resp1.Result()

	assertEqual(t, 200, res1.StatusCode)
	assertEqual(t, "", res1.Header.Get("Content-Encoding"))
	assertEqual(t, "Accept-Encoding", res1.Header.Get("Vary"))
	assertEqual(t, testBody, resp1.Body.Bytes())

	// but requests with accept-encoding:gzip are compressed if possible

	req2, _ := http.NewRequest("GET", "/whatever", nil)
	req2.Header.Set("Accept-Encoding", "gzip")
	resp2 := httptest.NewRecorder()
	handler.ServeHTTP(resp2, req2)
	res2 := resp2.Result()

	assertEqual(t, 200, res2.StatusCode)
	assertEqual(t, "gzip", res2.Header.Get("Content-Encoding"))
	assertEqual(t, "Accept-Encoding", res2.Header.Get("Vary"))
	assertEqual(t, gzipStrLevel(testBody, gzip.DefaultCompression), resp2.Body.Bytes())

	// content-type header is correctly set based on uncompressed body

	req3, _ := http.NewRequest("GET", "/whatever", nil)
	req3.Header.Set("Accept-Encoding", "gzip")
	res3 := httptest.NewRecorder()
	handler.ServeHTTP(res3, req3)

	assertEqual(t, http.DetectContentType([]byte(testBody)), res3.Header().Get("Content-Type"))

	// send compress request body with `AllowCompressedRequests`
	handler = newTestHandlerLevel(testBody, AllowCompressedRequests(true))

	var b bytes.Buffer
	writerGzip := gzip.NewWriter(&b)
	writerGzip.Write(testBody)
	writerGzip.Close()

	req5, _ := http.NewRequest("POST", "/whatever", &b)
	req5.Header.Set("Content-Encoding", "gzip")
	resp5 := httptest.NewRecorder()
	handler.ServeHTTP(resp5, req5)
	res5 := resp5.Result()

	assertEqual(t, 200, res5.StatusCode)

	body, _ := io.ReadAll(res5.Body)
	assertEqual(t, len(testBody), len(body))

	// send compress request body without `AllowCompressedRequests`
	writerGzip = gzip.NewWriter(&b)
	writerGzip.Write(testBody)
	writerGzip.Close()

	handler = newTestHandlerLevel(b.Bytes())

	req6, _ := http.NewRequest("POST", "/whatever", &b)
	resp6 := httptest.NewRecorder()
	handler.ServeHTTP(resp6, req6)
	res6 := resp6.Result()

	assertEqual(t, 200, res6.StatusCode)
	body, _ = io.ReadAll(res6.Body)
	assertEqual(t, b.Len(), len(body))
}

func TestGzipHandlerSmallBodyNoCompression(t *testing.T) {
	handler := newTestHandler(smallTestBody)

	req, _ := http.NewRequest("GET", "/whatever", nil)
	req.Header.Set("Accept-Encoding", "gzip")
	resp := httptest.NewRecorder()
	handler.ServeHTTP(resp, req)
	res := resp.Result()

	// with less than 1400 bytes the response should not be gzipped

	assertEqual(t, 200, res.StatusCode)
	assertEqual(t, "", res.Header.Get("Content-Encoding"))
	assertEqual(t, "Accept-Encoding", res.Header.Get("Vary"))
	assertEqual(t, smallTestBody, resp.Body.Bytes())

}

func TestGzipHandlerAlreadyCompressed(t *testing.T) {
	handler := newTestHandler(testBody)

	req, _ := http.NewRequest("GET", "/gzipped", nil)
	req.Header.Set("Accept-Encoding", "gzip")
	res := httptest.NewRecorder()
	handler.ServeHTTP(res, req)

	assertEqual(t, testBody, res.Body.Bytes())
}

func TestGzipHandlerRangeReply(t *testing.T) {
	handler := GzipHandler(
		http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Content-Range", "bytes 0-300/804")
			w.WriteHeader(http.StatusOK)
			w.Write([]byte(testBody))
		}))
	req, _ := http.NewRequest("GET", "/gzipped", nil)
	req.Header.Set("Accept-Encoding", "gzip")

	resp := httptest.NewRecorder()
	handler.ServeHTTP(resp, req)
	res := resp.Result()
	assertEqual(t, 200, res.StatusCode)
	assertEqual(t, "", res.Header.Get("Content-Encoding"))
	assertEqual(t, testBody, resp.Body.Bytes())
}

// A 206 response is a part of the representation and must not be compressed,
// also when it has no Content-Range header (the multipart/byteranges answer to
// a request for several ranges).
func TestGzipHandlerPartialContentNoRangeHeader(t *testing.T) {
	tests := []struct {
		name  string
		write func(w http.ResponseWriter)
	}{
		{"write", func(w http.ResponseWriter) {
			w.WriteHeader(http.StatusPartialContent)
			w.Write(testBody)
		}},
		{"flush", func(w http.ResponseWriter) {
			w.WriteHeader(http.StatusPartialContent)
			w.Write(testBody[:100])
			w.(http.Flusher).Flush()
			w.Write(testBody[100:])
		}},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.Header().Set("Content-Type", "multipart/byteranges; boundary=b")
				tt.write(w)
			}))
			req, _ := http.NewRequest("GET", "/", nil)
			req.Header.Set("Accept-Encoding", "gzip")

			resp := httptest.NewRecorder()
			handler.ServeHTTP(resp, req)
			res := resp.Result()
			assertEqual(t, http.StatusPartialContent, res.StatusCode)
			assertEqual(t, "", res.Header.Get("Content-Encoding"))
			assertEqual(t, testBody, resp.Body.Bytes())
		})
	}
}

func TestGzipHandlerAcceptRange(t *testing.T) {
	handler := GzipHandler(
		http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Accept-Ranges", "bytes")
			w.WriteHeader(http.StatusOK)
			w.Write([]byte(testBody))
		}))
	req, _ := http.NewRequest("GET", "/gzipped", nil)
	req.Header.Set("Accept-Encoding", "gzip")

	resp := httptest.NewRecorder()
	handler.ServeHTTP(resp, req)
	res := resp.Result()
	assertEqual(t, 200, res.StatusCode)
	assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
	assertEqual(t, "", res.Header.Get("Accept-Ranges"))
	zr, err := gzip.NewReader(resp.Body)
	assertNil(t, err)
	got, err := io.ReadAll(zr)
	assertNil(t, err)
	assertEqual(t, testBody, got)
}

func TestGzipHandlerKeepAcceptRange(t *testing.T) {
	wrapper, err := NewWrapper(KeepAcceptRanges())
	assertNil(t, err)
	handler := wrapper(
		http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Accept-Ranges", "bytes")
			w.WriteHeader(http.StatusOK)
			w.Write([]byte(testBody))
		}))
	req, _ := http.NewRequest("GET", "/gzipped", nil)
	req.Header.Set("Accept-Encoding", "gzip")

	resp := httptest.NewRecorder()
	handler.ServeHTTP(resp, req)
	res := resp.Result()
	assertEqual(t, 200, res.StatusCode)
	assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
	assertEqual(t, "bytes", res.Header.Get("Accept-Ranges"))
	zr, err := gzip.NewReader(resp.Body)
	assertNil(t, err)
	got, err := io.ReadAll(zr)
	assertNil(t, err)
	assertEqual(t, testBody, got)
}

func TestGzipHandlerSuffixETag(t *testing.T) {
	wrapper, err := NewWrapper(SuffixETag("-gzip"))
	assertNil(t, err)

	handlerWithETag := wrapper(
		http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Etag", `W/"1234"`)
			w.WriteHeader(http.StatusOK)
			w.Write([]byte(testBody))
		}))
	handlerWithoutETag := wrapper(
		http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.WriteHeader(http.StatusOK)
			w.Write([]byte(testBody))
		}))

	req, _ := http.NewRequest("GET", "/gzipped", nil)
	req.Header.Set("Accept-Encoding", "gzip")

	respWithEtag := httptest.NewRecorder()
	respWithoutEtag := httptest.NewRecorder()
	handlerWithETag.ServeHTTP(respWithEtag, req)
	handlerWithoutETag.ServeHTTP(respWithoutEtag, req)

	resWithEtag := respWithEtag.Result()
	assertEqual(t, 200, resWithEtag.StatusCode)
	assertEqual(t, "gzip", resWithEtag.Header.Get("Content-Encoding"))
	assertEqual(t, `W/"1234-gzip"`, resWithEtag.Header.Get("Etag"))
	zr, err := gzip.NewReader(resWithEtag.Body)
	assertNil(t, err)
	got, err := io.ReadAll(zr)
	assertNil(t, err)
	assertEqual(t, testBody, got)

	resWithoutEtag := respWithoutEtag.Result()
	assertEqual(t, 200, resWithoutEtag.StatusCode)
	assertEqual(t, "gzip", resWithoutEtag.Header.Get("Content-Encoding"))
	assertEqual(t, "", resWithoutEtag.Header.Get("Etag"))
	zr, err = gzip.NewReader(resWithoutEtag.Body)
	assertNil(t, err)
	got, err = io.ReadAll(zr)
	assertNil(t, err)
	assertEqual(t, testBody, got)
}

func TestGzipHandlerDropETag(t *testing.T) {
	wrapper, err := NewWrapper(DropETag())
	assertNil(t, err)

	handlerCompressed := wrapper(
		http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Etag", `W/"1234"`)
			w.WriteHeader(http.StatusOK)
			w.Write([]byte(testBody))
		}))
	handlerUncompressed := wrapper(
		http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Etag", `W/"1234"`)
			w.Header().Set(HeaderNoCompression, "true")
			w.WriteHeader(http.StatusOK)
			w.Write([]byte(testBody))
		}))

	req, _ := http.NewRequest("GET", "/gzipped", nil)
	req.Header.Set("Accept-Encoding", "gzip")

	respCompressed := httptest.NewRecorder()
	respUncompressed := httptest.NewRecorder()
	handlerCompressed.ServeHTTP(respCompressed, req)
	handlerUncompressed.ServeHTTP(respUncompressed, req)

	resCompressed := respCompressed.Result()
	assertEqual(t, 200, resCompressed.StatusCode)
	assertEqual(t, "gzip", resCompressed.Header.Get("Content-Encoding"))
	assertEqual(t, "", resCompressed.Header.Get("Etag"))
	zr, err := gzip.NewReader(resCompressed.Body)
	assertNil(t, err)
	got, err := io.ReadAll(zr)
	assertNil(t, err)
	assertEqual(t, testBody, got)

	resUncompressed := respUncompressed.Result()
	assertEqual(t, 200, resUncompressed.StatusCode)
	assertEqual(t, "", resUncompressed.Header.Get("Content-Encoding"))
	assertEqual(t, `W/"1234"`, resUncompressed.Header.Get("Etag"))
	got, err = io.ReadAll(resUncompressed.Body)
	assertNil(t, err)
	assertEqual(t, testBody, got)
}

func TestSuffixETagEncodingSpecific(t *testing.T) {
	tests := []struct {
		name           string
		suffix         string
		acceptEncoding string
		wantETag       string
	}{
		{"gzip-with-gzip-suffix", "-gzip", "gzip", `W/"1234-gzip"`},
		{"zstd-with-gzip-suffix", "-gzip", "zstd", `W/"1234-zstd"`},
		{"gzip-with-custom-suffix", "-compressed", "gzip", `W/"1234-compressed-gzip"`},
		{"zstd-with-custom-suffix", "-compressed", "zstd", `W/"1234-compressed-zstd"`},
		{"br-with-gzip-suffix", "-gzip", "br", `W/"1234-br"`},
		{"br-with-custom-suffix", "-compressed", "br", `W/"1234-compressed-br"`},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			wrapper, err := NewWrapper(SuffixETag(tt.suffix), BrotliImplementation(testBrotli))
			assertNil(t, err)

			handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.Header().Set("Etag", `W/"1234"`)
				w.Write(testBody)
			}))

			req, _ := http.NewRequest("GET", "/", nil)
			req.Header.Set("Accept-Encoding", tt.acceptEncoding)
			resp := httptest.NewRecorder()
			handler.ServeHTTP(resp, req)

			res := resp.Result()
			assertEqual(t, tt.wantETag, res.Header.Get("Etag"))
		})
	}
}

func TestNewGzipLevelHandler(t *testing.T) {
	handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(http.StatusOK)
		w.Write(testBody)
	})

	for lvl := gzip.StatelessCompression; lvl <= gzip.BestCompression; lvl++ {
		t.Run(fmt.Sprint(lvl), func(t *testing.T) {
			wrapper, err := NewWrapper(CompressionLevel(lvl))
			assertNil(t, err)

			req, _ := http.NewRequest("GET", "/whatever", nil)
			req.Header.Set("Accept-Encoding", "gzip")
			resp := httptest.NewRecorder()
			wrapper(handler).ServeHTTP(resp, req)
			res := resp.Result()

			assertEqual(t, 200, res.StatusCode)
			assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			assertEqual(t, "Accept-Encoding", res.Header.Get("Vary"))
			got := gzipStrLevel(testBody, lvl)
			if lvl != gzip.StatelessCompression {
				assertEqual(t, got, resp.Body.Bytes())
			}
			t.Log(lvl, len(got))
		})
	}
}

func TestNewGzipLevelHandlerReturnsErrorForInvalidLevels(t *testing.T) {
	var err error
	_, err = NewWrapper(CompressionLevel(-42))
	assertNotNil(t, err)

	_, err = NewWrapper(CompressionLevel(42))
	assertNotNil(t, err)
}

func TestMustNewGzipLevelHandlerWillPanic(t *testing.T) {
	defer func() {
		if r := recover(); r != nil {
			t.Error("panic was called with", r)
		}
	}()

	_ = GzipHandler(nil)
}

func TestGzipHandlerNoBody(t *testing.T) {
	tests := []struct {
		statusCode      int
		contentEncoding string
		emptyBody       bool
		body            []byte
	}{
		// Body must be empty.
		{http.StatusNoContent, "", true, nil},
		{http.StatusNotModified, "", true, nil},
		// Body is going to get gzip'd no matter what.
		{http.StatusOK, "", true, []byte{}},
		{http.StatusOK, "gzip", false, []byte(testBody)},
	}

	for num, test := range tests {
		t.Run(fmt.Sprintf("test-%d", num), func(t *testing.T) {
			handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.WriteHeader(test.statusCode)
				if test.body != nil {
					w.Write(test.body)
				}
			}))

			rec := httptest.NewRecorder()
			req := httptest.NewRequest(http.MethodGet, "/", nil)
			req.Header.Set("Accept-Encoding", "gzip")
			handler.ServeHTTP(rec, req)

			body, err := io.ReadAll(rec.Body)
			if err != nil {
				t.Fatalf("Unexpected error reading response body: %v", err)
			}

			header := rec.Header()
			assertEqual(t, test.contentEncoding, header.Get("Content-Encoding"))
			assertEqual(t, "Accept-Encoding", header.Get("Vary"))
			if test.emptyBody {
				assertEqual(t, 0, len(body))
			} else {
				assertNotEqual(t, 0, len(body))
				assertNotEqual(t, test.body, body)
			}
		})

	}
}

func TestGzipHandlerContentLength(t *testing.T) {
	testBodyBytes := []byte(testBody)
	tests := []struct {
		bodyLen   int
		bodies    [][]byte
		emptyBody bool
	}{
		{len(testBody), [][]byte{testBodyBytes}, false},
		// each of these writes is less than the DefaultMinSize
		{len(testBody), [][]byte{testBodyBytes[:200], testBodyBytes[200:]}, false},
		// without a defined Content-Length it should still gzip
		{0, [][]byte{testBodyBytes[:200], testBodyBytes[200:]}, false},
		// simulate a HEAD request with an empty write (to populate headers)
		{len(testBody), [][]byte{nil}, true},
	}

	// httptest.NewRecorder doesn't give you access to the Content-Length
	// header so instead, we create a server on a random port and make
	// a request to that instead
	ln, err := net.Listen("tcp", "localhost:")
	if err != nil {
		t.Fatalf("failed creating listen socket: %v", err)
	}
	defer ln.Close()
	srv := &http.Server{
		Handler: nil,
	}
	go srv.Serve(ln)

	for num, test := range tests {
		t.Run(fmt.Sprintf("test-%d", num), func(t *testing.T) {
			srv.Handler = GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				if test.bodyLen > 0 {
					w.Header().Set("Content-Length", strconv.Itoa(test.bodyLen))
				}
				for _, b := range test.bodies {
					w.Write(b)
				}
			}))
			req := &http.Request{
				Method: "GET",
				URL:    &url.URL{Path: "/", Scheme: "http", Host: ln.Addr().String()},
				Header: make(http.Header),
				Close:  true,
			}
			req.Header.Set("Accept-Encoding", "gzip")
			res, err := http.DefaultClient.Do(req)
			if err != nil {
				t.Fatalf("Unexpected error making http request in test iteration %d: %v", num, err)
			}
			defer res.Body.Close()

			body, err := io.ReadAll(res.Body)
			if err != nil {
				t.Fatalf("Unexpected error reading response body in test iteration %d: %v", num, err)
			}

			l, err := strconv.Atoi(res.Header.Get("Content-Length"))
			if err != nil {
				t.Fatalf("Unexpected error parsing Content-Length in test iteration %d: %v", num, err)
			}
			if test.emptyBody {
				assertEqual(t, 0, len(body))
				assertEqual(t, 0, l)
			} else {
				assertEqual(t, len(body), l)
			}
			assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			assertNotEqual(t, test.bodyLen, l)
		})
	}
}

func TestGzipHandlerMinSizeMustBePositive(t *testing.T) {
	_, err := NewWrapper(MinSize(-1))
	assertNotNil(t, err)
}

func TestGzipHandlerMinSize(t *testing.T) {
	responseLength := 0
	b := []byte{'x'}

	wrapper, _ := NewWrapper(MinSize(128))
	handler := wrapper(http.HandlerFunc(
		func(w http.ResponseWriter, r *http.Request) {
			// Write responses one byte at a time to ensure that the flush
			// mechanism, if used, is working properly.
			for i := 0; i < responseLength; i++ {
				n, err := w.Write(b)
				assertEqual(t, 1, n)
				assertNil(t, err)
			}
		},
	))

	r, _ := http.NewRequest("GET", "/whatever", &bytes.Buffer{})
	r.Header.Add("Accept-Encoding", "gzip")

	// Short response is not compressed
	responseLength = 127
	w := httptest.NewRecorder()
	handler.ServeHTTP(w, r)
	if w.Result().Header.Get(contentEncoding) == "gzip" {
		t.Error("Expected uncompressed response, got compressed")
	}

	// Long response is not compressed
	responseLength = 128
	w = httptest.NewRecorder()
	handler.ServeHTTP(w, r)
	if w.Result().Header.Get(contentEncoding) != "gzip" {
		t.Error("Expected compressed response, got uncompressed")
	}
}

type panicOnSecondWriteHeaderWriter struct {
	http.ResponseWriter
	headerWritten bool
}

func (w *panicOnSecondWriteHeaderWriter) WriteHeader(s int) {
	if w.headerWritten {
		panic("header already written")
	}
	w.headerWritten = true
	w.ResponseWriter.WriteHeader(s)
}

func TestGzipHandlerDoubleWriteHeader(t *testing.T) {
	handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Length", "15000")
		// Specifically write the header here
		w.WriteHeader(304)
		// Ensure that after a Write the header isn't triggered again on close
		w.Write(nil)
	}))
	wrapper := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w = &panicOnSecondWriteHeaderWriter{
			ResponseWriter: w,
		}
		handler.ServeHTTP(w, r)
	})

	rec := httptest.NewRecorder()
	req := httptest.NewRequest(http.MethodGet, "/", nil)
	req.Header.Set("Accept-Encoding", "gzip")
	wrapper.ServeHTTP(rec, req)
	body, err := io.ReadAll(rec.Body)
	if err != nil {
		t.Fatalf("Unexpected error reading response body: %v", err)
	}
	assertEqual(t, 0, len(body))
	header := rec.Header()
	assertEqual(t, "gzip", header.Get("Content-Encoding"))
	assertEqual(t, "Accept-Encoding", header.Get("Vary"))
	assertEqual(t, 304, rec.Code)
}

func TestStatusCodes(t *testing.T) {
	handler := GzipHandler(http.NotFoundHandler())
	r := httptest.NewRequest("GET", "/", nil)
	r.Header.Set("Accept-Encoding", "gzip")
	w := httptest.NewRecorder()
	handler.ServeHTTP(w, r)

	result := w.Result()
	if result.StatusCode != 404 {
		t.Errorf("StatusCode should have been 404 but was %d", result.StatusCode)
	}
}

func TestFlushBeforeWrite(t *testing.T) {
	b := []byte(testBody)
	handler := GzipHandler(http.HandlerFunc(func(rw http.ResponseWriter, req *http.Request) {
		rw.WriteHeader(http.StatusNotFound)
		rw.(http.Flusher).Flush()
		rw.Write(b)
	}))
	r := httptest.NewRequest(http.MethodGet, "/", nil)
	r.Header.Set("Accept-Encoding", "gzip")
	w := httptest.NewRecorder()
	handler.ServeHTTP(w, r)

	res := w.Result()
	assertEqual(t, http.StatusNotFound, res.StatusCode)
	assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
	assertNotEqual(t, b, w.Body.Bytes())
}

func TestFlushAfterWrite(t *testing.T) {
	b := testBody[:1000]
	handler := GzipHandler(http.HandlerFunc(func(rw http.ResponseWriter, req *http.Request) {
		rw.WriteHeader(http.StatusOK)
		rw.Write(b[0:1])
		rw.(http.Flusher).Flush()
		for i := range b[1:] {
			rw.Write(b[i+1 : i+2])
		}
	}))
	r := httptest.NewRequest(http.MethodGet, "/", nil)
	r.Header.Set("Accept-Encoding", "gzip")
	w := httptest.NewRecorder()
	handler.ServeHTTP(w, r)

	res := w.Result()
	assertEqual(t, http.StatusOK, res.StatusCode)
	assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
	gr, err := gzip.NewReader(w.Body)
	assertNil(t, err)
	got, err := io.ReadAll(gr)
	assertNil(t, err)
	assertEqual(t, b, got)
}

func TestFlushAfterWrite2(t *testing.T) {
	b := testBody[:1050]
	handler := GzipHandler(http.HandlerFunc(func(rw http.ResponseWriter, req *http.Request) {
		for i := range b {
			rw.Write(b[i : i+1])
		}
		rw.(http.Flusher).Flush()
	}))
	r := httptest.NewRequest(http.MethodGet, "/", nil)
	r.Header.Set("Accept-Encoding", "gzip")
	w := httptest.NewRecorder()
	handler.ServeHTTP(w, r)

	res := w.Result()
	assertEqual(t, http.StatusOK, res.StatusCode)
	assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
	gr, err := gzip.NewReader(w.Body)
	assertNil(t, err)
	got, err := io.ReadAll(gr)
	assertNil(t, err)
	assertEqual(t, b, got)
}

func TestFlushAfterWrite3(t *testing.T) {
	b := []byte(nil)
	gz, err := NewWrapper(MinSize(1000), CompressionLevel(gzip.BestSpeed))
	if err != nil {
		// Static params, so this is very unlikely.
		t.Fatal(err, "Unable to initialize server")
	}
	handler := gz(http.HandlerFunc(func(rw http.ResponseWriter, req *http.Request) {
		rw.WriteHeader(http.StatusOK)
		// rw.Write(nil)
		rw.(http.Flusher).Flush()
	}))
	r := httptest.NewRequest(http.MethodGet, "/", nil)
	r.Header.Set("Accept-Encoding", "gzip")
	w := httptest.NewRecorder()
	handler.ServeHTTP(w, r)

	res := w.Result()
	assertEqual(t, http.StatusOK, res.StatusCode)
	assertEqual(t, "", res.Header.Get("Content-Encoding"))
	assertEqual(t, b, w.Body.Bytes())
}

func TestImplementCloseNotifier(t *testing.T) {
	request := httptest.NewRequest(http.MethodGet, "/", nil)
	request.Header.Set(acceptEncoding, "gzip")
	GzipHandler(http.HandlerFunc(func(rw http.ResponseWriter, req *http.Request) {
		_, ok := rw.(http.CloseNotifier)
		// response writer must implement http.CloseNotifier
		assertEqual(t, true, ok)
	})).ServeHTTP(&mockRWCloseNotify{}, request)
}

func TestImplementFlusherAndCloseNotifier(t *testing.T) {
	request := httptest.NewRequest(http.MethodGet, "/", nil)
	request.Header.Set(acceptEncoding, "gzip")
	GzipHandler(http.HandlerFunc(func(rw http.ResponseWriter, req *http.Request) {
		_, okCloseNotifier := rw.(http.CloseNotifier)
		// response writer must implement http.CloseNotifier
		assertEqual(t, true, okCloseNotifier)
		_, okFlusher := rw.(http.Flusher)
		// "response writer must implement http.Flusher"
		assertEqual(t, true, okFlusher)
	})).ServeHTTP(&mockRWCloseNotify{}, request)
}

func TestNotImplementCloseNotifier(t *testing.T) {
	request := httptest.NewRequest(http.MethodGet, "/", nil)
	request.Header.Set(acceptEncoding, "gzip")
	GzipHandler(http.HandlerFunc(func(rw http.ResponseWriter, req *http.Request) {
		_, ok := rw.(http.CloseNotifier)
		// response writer must not implement http.CloseNotifier
		assertEqual(t, false, ok)
	})).ServeHTTP(httptest.NewRecorder(), request)
}

type mockRWCloseNotify struct{}

func (m *mockRWCloseNotify) CloseNotify() <-chan bool {
	panic("implement me")
}

func (m *mockRWCloseNotify) Header() http.Header {
	return http.Header{}
}

func (m *mockRWCloseNotify) Write([]byte) (int, error) {
	panic("implement me")
}

func (m *mockRWCloseNotify) WriteHeader(int) {
	panic("implement me")
}

// unwrapOnlyWriter exposes the wrapped writer only through Unwrap,
// not through http.Flusher or http.Hijacker.
type unwrapOnlyWriter struct {
	http.ResponseWriter
}

func (u unwrapOnlyWriter) Unwrap() http.ResponseWriter {
	return u.ResponseWriter
}

type hijackRecorder struct {
	*httptest.ResponseRecorder
	hijacked bool
}

func (h *hijackRecorder) Hijack() (net.Conn, *bufio.ReadWriter, error) {
	h.hijacked = true
	return nil, nil, nil
}

// noFlushWriter supports neither flushing nor Unwrap.
type noFlushWriter struct {
	header http.Header
	err    error
}

func (n *noFlushWriter) Header() http.Header {
	return n.header
}

func (n *noFlushWriter) Write(b []byte) (int, error) {
	if n.err != nil {
		return 0, n.err
	}
	return len(b), nil
}

func (n *noFlushWriter) WriteHeader(int) {}

func TestFlushThroughUnwrap(t *testing.T) {
	tests := []struct {
		name           string
		acceptEncoding string
		noCompression  bool
		wantEncoding   string
	}{
		{name: "compressed", acceptEncoding: "gzip", wantEncoding: "gzip"},
		{name: "plain", acceptEncoding: "gzip", noCompression: true},
		{name: "no accept-encoding"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			rec := httptest.NewRecorder()
			flushed := false
			handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				if tt.noCompression {
					w.Header().Set(HeaderNoCompression, "1")
				}
				w.Write(testBody)
				w.(http.Flusher).Flush()
				flushed = rec.Flushed
			}))
			r := httptest.NewRequest(http.MethodGet, "/", nil)
			r.Header.Set(acceptEncoding, tt.acceptEncoding)
			handler.ServeHTTP(unwrapOnlyWriter{rec}, r)

			assertEqual(t, true, flushed)
			assertEqual(t, tt.wantEncoding, rec.Header().Get(contentEncoding))
		})
	}
}

func TestFlushError(t *testing.T) {
	writeErr := errors.New("write failed")
	tests := []struct {
		name           string
		acceptEncoding string
		noCompression  bool
		writeErr       error
		wantErr        error
	}{
		{name: "compressed, not supported", acceptEncoding: "gzip", wantErr: http.ErrNotSupported},
		{name: "plain, not supported", acceptEncoding: "gzip", noCompression: true, wantErr: http.ErrNotSupported},
		{name: "no accept-encoding, not supported", wantErr: http.ErrNotSupported},
		{name: "compressed, write error", acceptEncoding: "gzip", writeErr: writeErr, wantErr: writeErr},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			var err error
			handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				if tt.noCompression {
					w.Header().Set(HeaderNoCompression, "1")
				}
				w.Write(testBody)
				err = http.NewResponseController(w).Flush()
			}))
			r := httptest.NewRequest(http.MethodGet, "/", nil)
			r.Header.Set(acceptEncoding, tt.acceptEncoding)
			handler.ServeHTTP(&noFlushWriter{header: http.Header{}, err: tt.writeErr}, r)

			if !errors.Is(err, tt.wantErr) {
				t.Fatalf("want %v, got %v", tt.wantErr, err)
			}
		})
	}
}

type flushErrorWriter struct {
	noFlushWriter
	flushErr error
}

func (w *flushErrorWriter) FlushError() error { return w.flushErr }

func TestFlushErrorWithHijacker(t *testing.T) {
	// Like net/http's HTTP/1.x writer, support both Hijack and FlushError.
	want := errors.New("flush failed")
	hj := &hijackRecorder{ResponseRecorder: httptest.NewRecorder()}
	rw := struct {
		*flushErrorWriter
		http.Hijacker
	}{
		&flushErrorWriter{noFlushWriter: noFlushWriter{header: http.Header{}}, flushErr: want},
		hj,
	}
	handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if err := http.NewResponseController(w).Flush(); !errors.Is(err, want) {
			t.Errorf("Flush: want %v, got %v", want, err)
		}
		_, _, err := w.(http.Hijacker).Hijack()
		assertNil(t, err)
	}))
	handler.ServeHTTP(rw, httptest.NewRequest(http.MethodGet, "/", nil))
	assertEqual(t, true, hj.hijacked)
}

func TestFlushErrorBufferedWrite(t *testing.T) {
	writeErr := errors.New("buffered write failed")
	flushErr := errors.New("flush failed")
	tests := []struct {
		name        string
		encoding    string
		contentType string
		writeErr    error
		flushErr    error
		wantErr     error
	}{
		{"plain write error", "gzip", "image/jpeg", writeErr, nil, writeErr},
		{"plain write error before flush error", "gzip", "image/jpeg", writeErr, flushErr, writeErr},
		{"plain flush error", "gzip", "image/jpeg", nil, flushErr, flushErr},
		{"plain success", "gzip", "image/jpeg", nil, nil, nil},
		{"gzip write error", "gzip", "text/plain", writeErr, nil, writeErr},
		{"zstd write error", "zstd", "text/plain", writeErr, nil, writeErr},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			var got error
			handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.Header().Set(contentType, tt.contentType)
				n, err := w.Write(smallTestBody)
				assertEqual(t, len(smallTestBody), n)
				assertNil(t, err)
				got = http.NewResponseController(w).Flush()
			}))
			r := httptest.NewRequest(http.MethodGet, "/", nil)
			r.Header.Set(acceptEncoding, tt.encoding)
			w := &flushErrorWriter{noFlushWriter: noFlushWriter{header: http.Header{}, err: tt.writeErr}, flushErr: tt.flushErr}
			handler.ServeHTTP(w, r)
			if !errors.Is(got, tt.wantErr) {
				t.Fatalf("Flush: want %v, got %v", tt.wantErr, got)
			}
		})
	}
}

// The pool must not keep the ResponseWriter reachable when Close fails to
// start compression, as with the jitter buffer and a failing write.
func TestCloseErrorReleasesResponseWriter(t *testing.T) {
	wrapper, err := NewWrapper(RandomJitter(32, 4096, false))
	if err != nil {
		t.Fatal(err)
	}
	var gw *GzipResponseWriter
	handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		gw, _ = w.(*GzipResponseWriter)
		if _, err := w.Write(testBody[:2000]); err != nil {
			t.Error(err)
		}
	}))
	var freed atomic.Bool
	func() {
		w := &noFlushWriter{header: http.Header{}, err: errors.New("write failed")}
		runtime.AddCleanup(w, func(freed *atomic.Bool) { freed.Store(true) }, &freed)
		r := httptest.NewRequest(http.MethodGet, "/", nil)
		r.Header.Set(acceptEncoding, "gzip")
		handler.ServeHTTP(w, r)
	}()
	if gw == nil {
		t.Fatal("handler did not get a *GzipResponseWriter")
	}
	for i := 0; i < 100 && !freed.Load(); i++ {
		runtime.GC()
		time.Sleep(time.Millisecond)
	}
	if !freed.Load() {
		t.Error("ResponseWriter still reachable from the pooled GzipResponseWriter")
	}
	runtime.KeepAlive(gw)
}

func TestHijackThroughUnwrap(t *testing.T) {
	rec := &hijackRecorder{ResponseRecorder: httptest.NewRecorder()}
	handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		_, _, err := w.(http.Hijacker).Hijack()
		assertNil(t, err)
	}))
	r := httptest.NewRequest(http.MethodGet, "/", nil)
	r.Header.Set(acceptEncoding, "gzip")
	handler.ServeHTTP(unwrapOnlyWriter{rec}, r)

	assertEqual(t, true, rec.hijacked)
}

func TestHijackNotSupported(t *testing.T) {
	var err error
	handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		_, _, err = w.(http.Hijacker).Hijack()
	}))
	r := httptest.NewRequest(http.MethodGet, "/", nil)
	r.Header.Set(acceptEncoding, "gzip")
	handler.ServeHTTP(unwrapOnlyWriter{httptest.NewRecorder()}, r)

	if !errors.Is(err, http.ErrNotSupported) {
		t.Fatalf("want %v, got %v", http.ErrNotSupported, err)
	}
}

func TestIgnoreSubsequentWriteHeader(t *testing.T) {
	handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(500)
		w.WriteHeader(404)
	}))
	r := httptest.NewRequest("GET", "/", nil)
	r.Header.Set("Accept-Encoding", "gzip")
	w := httptest.NewRecorder()
	handler.ServeHTTP(w, r)

	result := w.Result()
	if result.StatusCode != 500 {
		t.Errorf("StatusCode should have been 500 but was %d", result.StatusCode)
	}
}

func TestDontWriteWhenNotWrittenTo(t *testing.T) {
	// When using gzip as middleware without ANY writes in the handler,
	// ensure the gzip middleware doesn't touch the actual ResponseWriter
	// either.

	handler0 := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
	}))

	handler1 := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		handler0.ServeHTTP(w, r)
		w.WriteHeader(404) // this only works if gzip didn't do a WriteHeader(200)
	})

	r := httptest.NewRequest("GET", "/", nil)
	r.Header.Set("Accept-Encoding", "gzip")
	w := httptest.NewRecorder()
	handler1.ServeHTTP(w, r)

	result := w.Result()
	if result.StatusCode != 404 {
		t.Errorf("StatusCode should have been 404 but was %d", result.StatusCode)
	}
}

var contentTypeTests = []struct {
	name                 string
	contentType          string
	acceptedContentTypes []string
	expectedGzip         bool
}{
	{
		name:                 "Always gzip when content types are empty",
		contentType:          "",
		acceptedContentTypes: []string{},
		expectedGzip:         true,
	},
	{
		name:                 "MIME match",
		contentType:          "application/json",
		acceptedContentTypes: []string{"application/json"},
		expectedGzip:         true,
	},
	{
		name:                 "MIME no match",
		contentType:          "text/xml",
		acceptedContentTypes: []string{"application/json"},
		expectedGzip:         false,
	},
	{
		name:                 "MIME match with no other directive ignores non-MIME directives",
		contentType:          "application/json; charset=utf-8",
		acceptedContentTypes: []string{"application/json"},
		expectedGzip:         true,
	},
	{
		name:                 "MIME match with other directives requires all directives be equal, different charset",
		contentType:          "application/json; charset=ascii",
		acceptedContentTypes: []string{"application/json; charset=utf-8"},
		expectedGzip:         false,
	},
	{
		name:                 "MIME match with other directives requires all directives be equal, same charset",
		contentType:          "application/json; charset=utf-8",
		acceptedContentTypes: []string{"application/json; charset=utf-8"},
		expectedGzip:         true,
	},
	{
		name:                 "MIME match with other directives requires all directives be equal, missing charset",
		contentType:          "application/json",
		acceptedContentTypes: []string{"application/json; charset=ascii"},
		expectedGzip:         false,
	},
	{
		name:                 "MIME match case insensitive",
		contentType:          "Application/Json",
		acceptedContentTypes: []string{"application/json"},
		expectedGzip:         true,
	},
	{
		name:                 "MIME match ignore whitespace",
		contentType:          "application/json;charset=utf-8",
		acceptedContentTypes: []string{"application/json;            charset=utf-8"},
		expectedGzip:         true,
	},
}

func TestContentTypes(t *testing.T) {
	for _, tt := range contentTypeTests {
		t.Run(tt.name, func(t *testing.T) {
			handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.WriteHeader(http.StatusOK)
				w.Header().Set("Content-Type", tt.contentType)
				w.Write(testBody)
			})

			wrapper, err := NewWrapper(ContentTypes(tt.acceptedContentTypes))
			assertNil(t, err)

			req, _ := http.NewRequest("GET", "/whatever", nil)
			req.Header.Set("Accept-Encoding", "gzip")
			resp := httptest.NewRecorder()
			wrapper(handler).ServeHTTP(resp, req)
			res := resp.Result()

			assertEqual(t, 200, res.StatusCode)
			if tt.expectedGzip {
				assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			} else {
				assertNotEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			}
		})
		t.Run("not-"+tt.name, func(t *testing.T) {
			handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.WriteHeader(http.StatusOK)
				w.Header().Set("Content-Type", tt.contentType)
				w.Write(testBody)
			})

			wrapper, err := NewWrapper(ExceptContentTypes(tt.acceptedContentTypes))
			assertNil(t, err)

			req, _ := http.NewRequest("GET", "/whatever", nil)
			req.Header.Set("Accept-Encoding", "gzip")
			resp := httptest.NewRecorder()
			wrapper(handler).ServeHTTP(resp, req)
			res := resp.Result()

			assertEqual(t, 200, res.StatusCode)
			if !tt.expectedGzip {
				assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			} else {
				assertNotEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			}
		})
		t.Run("disable-"+tt.name, func(t *testing.T) {
			handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.Header().Set("Content-Type", tt.contentType)
				w.Header().Set(HeaderNoCompression, "plz")
				w.WriteHeader(http.StatusOK)
				w.Write(testBody)
			})

			wrapper, err := NewWrapper(ContentTypes(tt.acceptedContentTypes))
			assertNil(t, err)

			req, _ := http.NewRequest("GET", "/whatever", nil)
			req.Header.Set("Accept-Encoding", "gzip")
			resp := httptest.NewRecorder()
			wrapper(handler).ServeHTTP(resp, req)
			res := resp.Result()

			assertEqual(t, 200, res.StatusCode)
			assertNotEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			_, ok := res.Header[HeaderNoCompression]
			assertEqual(t, false, ok)
		})
		t.Run("head-req"+tt.name, func(t *testing.T) {
			handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.Header().Set("Content-Type", tt.contentType)
				w.Header().Set(HeaderNoCompression, "plz")
				w.WriteHeader(http.StatusOK)
			})

			wrapper, err := NewWrapper(ContentTypes(tt.acceptedContentTypes))
			assertNil(t, err)

			req, _ := http.NewRequest("HEAD", "/whatever", nil)
			req.Header.Set("Accept-Encoding", "gzip")
			resp := httptest.NewRecorder()
			wrapper(handler).ServeHTTP(resp, req)
			res := resp.Result()

			assertEqual(t, 200, res.StatusCode)
			assertNotEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			_, ok := res.Header[HeaderNoCompression]
			assertEqual(t, false, ok)
		})
		t.Run("head-req-no-ok"+tt.name, func(t *testing.T) {
			handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.Header().Set("Content-Type", tt.contentType)
				w.Header().Set(HeaderNoCompression, "plz")
			})

			wrapper, err := NewWrapper(ContentTypes(tt.acceptedContentTypes))
			assertNil(t, err)

			req, _ := http.NewRequest("HEAD", "/whatever", nil)
			req.Header.Set("Accept-Encoding", "gzip")
			resp := httptest.NewRecorder()
			wrapper(handler).ServeHTTP(resp, req)
			res := resp.Result()

			assertEqual(t, 200, res.StatusCode)
			assertNotEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			_, ok := res.Header[HeaderNoCompression]
			assertEqual(t, false, ok)
		})
		t.Run("req-no-ok-write"+tt.name, func(t *testing.T) {
			handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.Header().Set("Content-Type", tt.contentType)
				w.Header().Set(HeaderNoCompression, "plz")
				w.Write(testBody)
			})

			wrapper, err := NewWrapper(ContentTypes(tt.acceptedContentTypes))
			assertNil(t, err)

			req, _ := http.NewRequest("GET", "/whatever", nil)
			req.Header.Set("Accept-Encoding", "")
			resp := httptest.NewRecorder()
			wrapper(handler).ServeHTTP(resp, req)
			res := resp.Result()

			assertEqual(t, 200, res.StatusCode)
			assertNotEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			_, ok := res.Header[HeaderNoCompression]
			assertEqual(t, false, ok)
		})
	}
}

func TestFlush(t *testing.T) {
	for _, tt := range contentTypeTests {
		t.Run(tt.name, func(t *testing.T) {
			handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.WriteHeader(http.StatusOK)
				w.Header().Set("Content-Type", tt.contentType)
				tb := testBody
				for len(tb) > 0 {
					// Write 100 bytes per run
					// Detection should not be affected (we send 100 bytes)
					toWrite := min(100, len(tb))
					_, err := w.Write(tb[:toWrite])
					if err != nil {
						t.Fatal(err)
					}
					// Flush between each write
					w.(http.Flusher).Flush()
					tb = tb[toWrite:]
				}
			})

			wrapper, err := NewWrapper(ContentTypes(tt.acceptedContentTypes))
			assertNil(t, err)

			req, _ := http.NewRequest("GET", "/whatever", nil)
			req.Header.Set("Accept-Encoding", "gzip")
			// This doesn't allow checking flushes, but we validate if content is correct.
			resp := httptest.NewRecorder()
			wrapper(handler).ServeHTTP(resp, req)
			res := resp.Result()

			assertEqual(t, 200, res.StatusCode)
			if tt.expectedGzip {
				assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
				zr, err := gzip.NewReader(resp.Body)
				assertNil(t, err)
				got, err := io.ReadAll(zr)
				assertNil(t, err)
				assertEqual(t, testBody, got)

			} else {
				assertNotEqual(t, "gzip", res.Header.Get("Content-Encoding"))
				got, err := io.ReadAll(resp.Body)
				assertNil(t, err)
				assertEqual(t, testBody, got)
			}
		})
	}
}

func TestRandomJitter(t *testing.T) {
	r := httptest.NewRequest("GET", "/", nil)
	r.Header.Set("Accept-Encoding", "gzip")

	// 4KB input, incompressible to avoid compression variations.
	rng := rand.New(rand.NewSource(0))
	payload := make([]byte, 4096)
	_, err := io.ReadFull(rng, payload)
	if err != nil {
		t.Fatal(err)
	}

	wrapper, err := NewWrapper(RandomJitter(256, 1024, false), MinSize(10))
	if err != nil {
		t.Fatal(err)
	}
	writePayload := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write(payload)
	})
	referenceHandler := GzipHandler(writePayload)
	w := httptest.NewRecorder()
	referenceHandler.ServeHTTP(w, r)
	result := w.Result()
	refBody, err := io.ReadAll(result.Body)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("Unmodified length: %d", len(refBody))

	handler := wrapper(writePayload)
	w = httptest.NewRecorder()
	handler.ServeHTTP(w, r)

	result = w.Result()
	b, err := io.ReadAll(result.Body)
	if err != nil {
		t.Fatal(err)
	}

	if len(refBody) == len(b) {
		t.Fatal("padding was not applied")
	}

	if err != nil {
		t.Fatal(err)
	}
	changed := false
	for i := range 10 {
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		b2, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}
		changed = changed || len(b2) != len(b)
		t.Logf("attempt %d length: %d. padding: %d.", i, len(b2), len(b2)-len(refBody))
		if len(b2) <= len(refBody) {
			t.Errorf("no padding applied,")
		}
		if i == 0 && changed {
			t.Error("length changed without payload change", len(b), "->", len(b2))
		}
		// Mutate...
		payload[0]++
		b = b2
	}
	if !changed {
		t.Errorf("no change after 9 attempts")
	}

	// Write one byte at the time to test buffer flushing.
	handler = wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		for i := range payload {
			w.Write([]byte{payload[i]})
		}
	}))

	for i := range 10 {
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		b2, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}

		t.Logf("attempt %d length: %d. padding: %d.", i, len(b2), len(b2)-len(refBody))
		if len(b2) <= len(refBody) {
			t.Errorf("no padding applied,")
		}
		if i > 0 && len(b2) != len(b) {
			t.Error("length changed without payload change", len(b), "->", len(b2))
		}
		// Mutate, buf after the buffer...
		payload[2048]++
		b = b2
	}

	// Write less than buffer
	handler = wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write(payload[:512])
	}))
	changed = false
	for i := range 10 {
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		b2, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}
		if i > 0 {
			changed = changed || len(b2) != len(b)
		}
		t.Logf("attempt %d length: %d. padding: %d.", i, len(b2), len(b2)-512)
		if len(b2) <= 512 {
			t.Errorf("no padding applied,")
		}
		// Mutate...
		payload[500]++
		b = b2
	}
	if !changed {
		t.Errorf("no change after 9 attempts")
	}

	// Write less than buffer, with flush in between.
	// Checksum should be of all before flush.
	handler = wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write(payload[:256])
		w.(http.Flusher).Flush()
		w.Write(payload[256:512])
	}))

	changed = false
	for i := range 10 {
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		b2, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}
		if i > 0 {
			changed = changed || len(b2) != len(b)
		}
		t.Logf("attempt %d length: %d. padding: %d.", i, len(b2), len(b2)-512)
		if len(b2) <= 512 {
			t.Errorf("no padding applied,")
		}
		// Mutate...
		payload[200]++
		b = b2
	}
	if !changed {
		t.Errorf("no change after 9 attempts")
	}

	// Mutate *after* the flush.
	// Should no longer affect length.
	for i := range 10 {
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		b2, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}
		if i > 0 {
			changed = len(b2) != len(b)
			if changed {
				t.Errorf("mutating after flush seems to have affected output")
			}
		}
		t.Logf("attempt %d length: %d. padding: %d.", i, len(b2), len(b2)-512)
		if len(b2) <= 512 {
			t.Errorf("no padding applied,")
		}
		// Mutate...
		payload[400]++
		b = b2
	}

	// Test non-content aware jitter
	wrapper, err = NewWrapper(RandomJitter(256, -1, false), MinSize(10))
	if err != nil {
		t.Fatal(err)
	}
	handler = wrapper(writePayload)
	changed = false
	for i := range 10 {
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		b2, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}
		if i > 0 {
			changed = changed || len(b2) != len(b)
		}
		t.Logf("attempt %d length: %d. padding: %d.", i, len(b2), len(b2)-len(refBody))
		if len(b2) <= len(refBody) {
			t.Errorf("no padding applied,")
		}

		// Do not mutate...
		// Update last payload.
		b = b2
	}
	if !changed {
		t.Errorf("no change after 9 attempts")
	}
}

// TestRandomJitterBufferWriteSizeIndependent verifies that when jitterBuffer is
// smaller than the internal write buffer (wantBuf = max(minSize, 512)), the
// padding seed only hashes the first jitterBuffer bytes — not the entire
// internal buffer — so output does not depend on Write() chunking (#1191).
func TestRandomJitterBufferWriteSizeIndependent(t *testing.T) {
	r := httptest.NewRequest("GET", "/", nil)
	r.Header.Set("Accept-Encoding", "gzip")

	rng := rand.New(rand.NewSource(1))
	payload := make([]byte, 4096)
	if _, err := io.ReadFull(rng, payload); err != nil {
		t.Fatal(err)
	}

	// jitterBuffer=64 << wantBuf (max(minSize,512)=512). Before the fix, a
	// single large Write hashed all 512 buffered bytes while byte-at-a-time
	// Writes hashed only 64, producing different padding.
	const jitterBuf = 64
	for _, paranoid := range []bool{false, true} {
		t.Run(fmt.Sprintf("paranoid=%v", paranoid), func(t *testing.T) {
			wrapper, err := NewWrapper(RandomJitter(256, jitterBuf, paranoid), MinSize(10))
			if err != nil {
				t.Fatal(err)
			}

			serve := func(write func(http.ResponseWriter)) int {
				h := wrapper(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
					write(w)
				}))
				rec := httptest.NewRecorder()
				h.ServeHTTP(rec, r)
				body, err := io.ReadAll(rec.Result().Body)
				if err != nil {
					t.Fatal(err)
				}
				return len(body)
			}

			oneShot := serve(func(w http.ResponseWriter) {
				w.Write(payload)
			})
			chunked := serve(func(w http.ResponseWriter) {
				for i := range payload {
					w.Write([]byte{payload[i]})
				}
			})
			// Large first chunk past jitterBuffer, then rest.
			chunkedLarge := serve(func(w http.ResponseWriter) {
				w.Write(payload[:1024])
				w.Write(payload[1024:])
			})

			if oneShot != chunked {
				t.Errorf("one-shot Write len %d != byte-at-a-time len %d", oneShot, chunked)
			}
			if oneShot != chunkedLarge {
				t.Errorf("one-shot Write len %d != large-then-rest len %d", oneShot, chunkedLarge)
			}

			// Mutating only past jitterBuffer must not change padding length.
			payload2 := bytes.Clone(payload)
			payload2[jitterBuf]++
			payload2[jitterBuf+100]++
			mutated := serve(func(w http.ResponseWriter) {
				w.Write(payload2)
			})
			if mutated != oneShot {
				t.Errorf("mutating after jitterBuffer changed length: got %d, want %d", mutated, oneShot)
			}

			// Mutating within jitterBuffer should change padding (usually).
			payload3 := bytes.Clone(payload)
			changed := false
			for i := range jitterBuf {
				payload3[i]++
				mutIn := serve(func(w http.ResponseWriter) {
					w.Write(payload3)
				})
				if mutIn != oneShot {
					changed = true
					break
				}
			}
			if !changed {
				t.Error("mutating within jitterBuffer never changed padding length")
			}
		})
	}
}

func TestRandomJitterParanoid(t *testing.T) {
	r := httptest.NewRequest("GET", "/", nil)
	r.Header.Set("Accept-Encoding", "gzip")

	// 4KB input, incompressible to avoid compression variations.
	rng := rand.New(rand.NewSource(0))
	payload := make([]byte, 4096)
	_, err := io.ReadFull(rng, payload)
	if err != nil {
		t.Fatal(err)
	}

	wrapper, err := NewWrapper(RandomJitter(256, 1024, true), MinSize(10))
	if err != nil {
		t.Fatal(err)
	}
	writePayload := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write(payload)
	})
	referenceHandler := GzipHandler(writePayload)
	w := httptest.NewRecorder()
	referenceHandler.ServeHTTP(w, r)
	result := w.Result()
	refBody, err := io.ReadAll(result.Body)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("Unmodified length: %d", len(refBody))

	handler := wrapper(writePayload)
	w = httptest.NewRecorder()
	handler.ServeHTTP(w, r)

	result = w.Result()
	b, err := io.ReadAll(result.Body)
	if err != nil {
		t.Fatal(err)
	}

	if len(refBody) == len(b) {
		t.Fatal("padding was not applied")
	}

	if err != nil {
		t.Fatal(err)
	}
	changed := false
	for i := range 10 {
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		b2, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}
		changed = changed || len(b2) != len(b)
		t.Logf("attempt %d length: %d. padding: %d.", i, len(b2), len(b2)-len(refBody))
		if len(b2) <= len(refBody) {
			t.Errorf("no padding applied,")
		}
		if i == 0 && changed {
			t.Error("length changed without payload change", len(b), "->", len(b2))
		}
		// Mutate...
		payload[0]++
		b = b2
	}
	if !changed {
		t.Errorf("no change after 9 attempts")
	}

	// Write one byte at the time to test buffer flushing.
	handler = wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		for i := range payload {
			w.Write([]byte{payload[i]})
		}
	}))

	for i := range 10 {
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		b2, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}

		t.Logf("attempt %d length: %d. padding: %d.", i, len(b2), len(b2)-len(refBody))
		if len(b2) <= len(refBody) {
			t.Errorf("no padding applied,")
		}
		if i > 0 && len(b2) != len(b) {
			t.Error("length changed without payload change", len(b), "->", len(b2))
		}
		// Mutate, buf after the buffer...
		payload[2048]++
		b = b2
	}

	// Write less than buffer
	handler = wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write(payload[:512])
	}))
	changed = false
	for i := range 10 {
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		b2, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}
		if i > 0 {
			changed = changed || len(b2) != len(b)
		}
		t.Logf("attempt %d length: %d. padding: %d.", i, len(b2), len(b2)-512)
		if len(b2) <= 512 {
			t.Errorf("no padding applied,")
		}
		// Mutate...
		payload[500]++
		b = b2
	}
	if !changed {
		t.Errorf("no change after 9 attempts")
	}

	// Write less than buffer, with flush in between.
	// Checksum should be of all before flush.
	handler = wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write(payload[:256])
		w.(http.Flusher).Flush()
		w.Write(payload[256:512])
	}))

	changed = false
	for i := range 10 {
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		b2, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}
		if i > 0 {
			changed = changed || len(b2) != len(b)
		}
		t.Logf("attempt %d length: %d. padding: %d.", i, len(b2), len(b2)-512)
		if len(b2) <= 512 {
			t.Errorf("no padding applied,")
		}
		// Mutate...
		payload[200]++
		b = b2
	}
	if !changed {
		t.Errorf("no change after 9 attempts")
	}

	// Mutate *after* the flush.
	// Should no longer affect length.
	for i := range 10 {
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		b2, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}
		if i > 0 {
			changed = len(b2) != len(b)
			if changed {
				t.Errorf("mutating after flush seems to have affected output")
			}
		}
		t.Logf("attempt %d length: %d. padding: %d.", i, len(b2), len(b2)-512)
		if len(b2) <= 512 {
			t.Errorf("no padding applied,")
		}
		// Mutate...
		payload[400]++
		b = b2
	}

	// Test non-content aware jitter
	wrapper, err = NewWrapper(RandomJitter(256, -1, true), MinSize(10))
	if err != nil {
		t.Fatal(err)
	}
	handler = wrapper(writePayload)
	changed = false
	for i := range 10 {
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		b2, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}
		if i > 0 {
			changed = changed || len(b2) != len(b)
		}
		t.Logf("attempt %d length: %d. padding: %d.", i, len(b2), len(b2)-len(refBody))
		if len(b2) <= len(refBody) {
			t.Errorf("no padding applied,")
		}

		// Do not mutate...
		// Update last payload.
		b = b2
	}
	if !changed {
		t.Errorf("no change after 9 attempts")
	}
}

var contentTypeTest2 = []struct {
	name         string
	contentType  string
	expectedGzip bool
}{
	{
		name:         "Always gzip when content types are empty",
		contentType:  "",
		expectedGzip: true,
	},
	{
		name:         "MIME match",
		contentType:  "application/json",
		expectedGzip: true,
	},
	{
		name:         "MIME no match",
		contentType:  "text/xml",
		expectedGzip: true,
	},

	{
		name:         "MIME match case insensitive",
		contentType:  "Video/Something",
		expectedGzip: false,
	},
	{
		name:         "MIME match case insensitive",
		contentType:  "audio/Something",
		expectedGzip: false,
	},
	{
		name:         "MIME match ignore whitespace",
		contentType:  " video/mp4",
		expectedGzip: false,
	},
	{
		name:         "without prefix..",
		contentType:  "avideo/mp4",
		expectedGzip: true,
	},
	{
		name:         "application/zip",
		contentType:  "application/zip;lalala",
		expectedGzip: false,
	},
	{
		name:         "x-zip-compressed",
		contentType:  "application/x-zip-compressed",
		expectedGzip: false,
	},
	{
		name:         "application/x-gzip",
		contentType:  "application/x-gzip",
		expectedGzip: false,
	},
}

func TestDefaultContentTypes(t *testing.T) {
	for _, tt := range contentTypeTest2 {
		t.Run(tt.name, func(t *testing.T) {
			handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.WriteHeader(http.StatusOK)
				w.Header().Set("Content-Type", tt.contentType)
				w.Write(testBody)
			})

			wrapper, err := NewWrapper()
			assertNil(t, err)

			req, _ := http.NewRequest("GET", "/whatever", nil)
			req.Header.Set("Accept-Encoding", "gzip")
			resp := httptest.NewRecorder()
			wrapper(handler).ServeHTTP(resp, req)
			res := resp.Result()

			assertEqual(t, 200, res.StatusCode)
			if tt.expectedGzip {
				assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			} else {
				assertNotEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			}
		})
	}
}

var sniffTests = []struct {
	desc        string
	data        []byte
	contentType string
}{
	// Some nonsense.
	{"Empty", []byte{}, "text/plain; charset=utf-8"},
	{"Binary", []byte{1, 2, 3}, "application/octet-stream"},

	{"HTML document #1", []byte(`<HtMl><bOdY>blah blah blah</body></html>`), "text/html; charset=utf-8"},
	{"HTML document #2", []byte(`<HTML></HTML>`), "text/html; charset=utf-8"},
	{"HTML document #3 (leading whitespace)", []byte(`   <!DOCTYPE HTML>...`), "text/html; charset=utf-8"},
	{"HTML document #4 (leading CRLF)", []byte("\r\n<html>..."), "text/html; charset=utf-8"},

	{"Plain text", []byte(`This is not HTML. It has ☃ though.`), "text/plain; charset=utf-8"},

	{"XML", []byte("\n<?xml!"), "text/xml; charset=utf-8"},

	// Image types.
	{"Windows icon", []byte("\x00\x00\x01\x00"), "image/x-icon"},
	{"Windows cursor", []byte("\x00\x00\x02\x00"), "image/x-icon"},
	{"BMP image", []byte("BM..."), "image/bmp"},
	{"GIF 87a", []byte(`GIF87a`), "image/gif"},
	{"GIF 89a", []byte(`GIF89a...`), "image/gif"},
	{"WEBP image", []byte("RIFF\x00\x00\x00\x00WEBPVP"), "image/webp"},
	{"PNG image", []byte("\x89PNG\x0D\x0A\x1A\x0A"), "image/png"},
	{"JPEG image", []byte("\xFF\xD8\xFF"), "image/jpeg"},

	// Audio types.
	{"MIDI audio", []byte("MThd\x00\x00\x00\x06\x00\x01"), "audio/midi"},
	{"MP3 audio/MPEG audio", []byte("ID3\x03\x00\x00\x00\x00\x0f"), "audio/mpeg"},
	{"WAV audio #1", []byte("RIFFb\xb8\x00\x00WAVEfmt \x12\x00\x00\x00\x06"), "audio/wave"},
	{"WAV audio #2", []byte("RIFF,\x00\x00\x00WAVEfmt \x12\x00\x00\x00\x06"), "audio/wave"},
	{"AIFF audio #1", []byte("FORM\x00\x00\x00\x00AIFFCOMM\x00\x00\x00\x12\x00\x01\x00\x00\x57\x55\x00\x10\x40\x0d\xf3\x34"), "audio/aiff"},

	{"OGG audio", []byte("OggS\x00\x02\x00\x00\x00\x00\x00\x00\x00\x00\x7e\x46\x00\x00\x00\x00\x00\x00\x1f\xf6\xb4\xfc\x01\x1e\x01\x76\x6f\x72"), "application/ogg"},
	{"Must not match OGG", []byte("owow\x00"), "application/octet-stream"},
	{"Must not match OGG", []byte("oooS\x00"), "application/octet-stream"},
	{"Must not match OGG", []byte("oggS\x00"), "application/octet-stream"},

	// Video types.
	{"MP4 video", []byte("\x00\x00\x00\x18ftypmp42\x00\x00\x00\x00mp42isom<\x06t\xbfmdat"), "video/mp4"},
	{"AVI video #1", []byte("RIFF,O\n\x00AVI LISTÀ"), "video/avi"},
	{"AVI video #2", []byte("RIFF,\n\x00\x00AVI LISTÀ"), "video/avi"},

	// Font types.
	// {"MS.FontObject", []byte("\x00\x00")},
	{"TTF sample  I", []byte("\x00\x01\x00\x00\x00\x17\x01\x00\x00\x04\x01\x60\x4f"), "font/ttf"},
	{"TTF sample II", []byte("\x00\x01\x00\x00\x00\x0e\x00\x80\x00\x03\x00\x60\x46"), "font/ttf"},

	{"OTTO sample  I", []byte("\x4f\x54\x54\x4f\x00\x0e\x00\x80\x00\x03\x00\x60\x42\x41\x53\x45"), "font/otf"},

	{"woff sample  I", []byte("\x77\x4f\x46\x46\x00\x01\x00\x00\x00\x00\x30\x54\x00\x0d\x00\x00"), "font/woff"},
	{"woff2 sample", []byte("\x77\x4f\x46\x32\x00\x01\x00\x00\x00"), "font/woff2"},
	{"wasm sample", []byte("\x00\x61\x73\x6d\x01\x00"), "application/wasm"},

	// Archive types
	{"RAR v1.5-v4.0", []byte("Rar!\x1A\x07\x00"), "application/x-rar-compressed"},
	{"RAR v5+", []byte("Rar!\x1A\x07\x01\x00"), "application/x-rar-compressed"},
	{"Incorrect RAR v1.5-v4.0", []byte("Rar \x1A\x07\x00"), "application/octet-stream"},
	{"Incorrect RAR v5+", []byte("Rar \x1A\x07\x01\x00"), "application/octet-stream"},
}

func TestNoContentTypeWhenNoContent(t *testing.T) {
	handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(http.StatusNoContent)
	})

	wrapper, err := NewWrapper()
	assertNil(t, err)

	req, _ := http.NewRequest("GET", "/", nil)
	req.Header.Set("Accept-Encoding", "gzip")
	resp := httptest.NewRecorder()
	wrapper(handler).ServeHTTP(resp, req)
	res := resp.Result()

	assertEqual(t, http.StatusNoContent, res.StatusCode)
	assertEqual(t, "", res.Header.Get("Content-Type"))

}

func TestNoContentTypeWhenNoBody(t *testing.T) {
	handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(http.StatusOK)
	})

	wrapper, err := NewWrapper()
	assertNil(t, err)

	req, _ := http.NewRequest("GET", "/", nil)
	req.Header.Set("Accept-Encoding", "gzip")
	resp := httptest.NewRecorder()
	wrapper(handler).ServeHTTP(resp, req)
	res := resp.Result()

	assertEqual(t, http.StatusOK, res.StatusCode)
	assertEqual(t, "", res.Header.Get("Content-Type"))

}

func TestContentTypeDetect(t *testing.T) {
	for _, tt := range sniffTests {
		t.Run(tt.desc, func(t *testing.T) {
			handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.WriteHeader(http.StatusOK)
				for i := range tt.data {
					// Do one byte writes...
					w.Write([]byte{tt.data[i]})
				}
				w.Write(testBody)
			})

			wrapper, err := NewWrapper()
			assertNil(t, err)

			req, _ := http.NewRequest("GET", "/whatever", nil)
			req.Header.Set("Accept-Encoding", "gzip")
			resp := httptest.NewRecorder()
			wrapper(handler).ServeHTTP(resp, req)
			res := resp.Result()

			assertEqual(t, 200, res.StatusCode)
			assertEqual(t, tt.contentType, res.Header.Get("Content-Type"))
			shouldGZ := DefaultContentTypeFilter(tt.contentType)
			if shouldGZ {
				assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			} else {
				assertNotEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			}
		})
		t.Run(tt.desc+"empty", func(t *testing.T) {
			handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.Header().Set("Content-Type", "")
				w.WriteHeader(http.StatusOK)
				for i := range tt.data {
					// Do one byte writes...
					w.Write([]byte{tt.data[i]})
				}
				w.Write(testBody)
			})

			wrapper, err := NewWrapper()
			assertNil(t, err)

			req, _ := http.NewRequest("GET", "/whatever", nil)
			req.Header.Set("Accept-Encoding", "gzip")
			resp := httptest.NewRecorder()
			wrapper(handler).ServeHTTP(resp, req)
			res := resp.Result()

			assertEqual(t, 200, res.StatusCode)
			// Is Content-Type still empty?
			assertEqual(t, "", res.Header.Get("Content-Type"))
			shouldGZ := DefaultContentTypeFilter(tt.contentType)
			if shouldGZ {
				assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			} else {
				assertNotEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			}
		})
		t.Run(tt.desc+"flush", func(t *testing.T) {
			handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.Header().Set("Content-Type", "")
				w.WriteHeader(http.StatusOK)
				for i := range tt.data {
					// Do one byte writes...
					w.Write([]byte{tt.data[i]})
				}
				w.(http.Flusher).Flush()
				w.Write(testBody)
			})

			wrapper, err := NewWrapper()
			assertNil(t, err)

			req, _ := http.NewRequest("GET", "/whatever", nil)
			req.Header.Set("Accept-Encoding", "gzip")
			resp := httptest.NewRecorder()
			wrapper(handler).ServeHTTP(resp, req)
			res := resp.Result()

			assertEqual(t, 200, res.StatusCode)
			// Is Content-Type still empty?
			assertEqual(t, "", res.Header.Get("Content-Type"))
			shouldGZ := DefaultContentTypeFilter(tt.contentType)
			if shouldGZ {
				assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			} else {
				assertNotEqual(t, "gzip", res.Header.Get("Content-Encoding"))
			}
		})
	}
}

// --------------------------------------------------------------------

func BenchmarkGzipHandler_S2k(b *testing.B) {
	benchmark(b, false, 2048, CompressionLevel(gzip.DefaultCompression))
}
func BenchmarkGzipHandler_S20k(b *testing.B) {
	benchmark(b, false, 20480, CompressionLevel(gzip.DefaultCompression))
}
func BenchmarkGzipHandler_S100k(b *testing.B) {
	benchmark(b, false, 102400, CompressionLevel(gzip.DefaultCompression))
}
func BenchmarkGzipHandler_P2k(b *testing.B) {
	benchmark(b, true, 2048, CompressionLevel(gzip.DefaultCompression))
}
func BenchmarkGzipHandler_P20k(b *testing.B) {
	benchmark(b, true, 20480, CompressionLevel(gzip.DefaultCompression))
}
func BenchmarkGzipHandler_P100k(b *testing.B) {
	benchmark(b, true, 102400, CompressionLevel(gzip.DefaultCompression))
}

func BenchmarkGzipBestSpeedHandler_S2k(b *testing.B) {
	benchmark(b, false, 2048, CompressionLevel(gzip.BestSpeed))
}
func BenchmarkGzipBestSpeedHandler_S20k(b *testing.B) {
	benchmark(b, false, 20480, CompressionLevel(gzip.BestSpeed))
}
func BenchmarkGzipBestSpeedHandler_S100k(b *testing.B) {
	benchmark(b, false, 102400, CompressionLevel(gzip.BestSpeed))
}
func BenchmarkGzipBestSpeedHandler_P2k(b *testing.B) {
	benchmark(b, true, 2048, CompressionLevel(gzip.BestSpeed))
}
func BenchmarkGzipBestSpeedHandler_P20k(b *testing.B) {
	benchmark(b, true, 20480, CompressionLevel(gzip.BestSpeed))
}
func BenchmarkGzipBestSpeedHandler_P100k(b *testing.B) {
	benchmark(b, true, 102400, CompressionLevel(gzip.BestSpeed))
}

func Benchmark2kJitter(b *testing.B) {
	benchmark(b, false, 2048, CompressionLevel(gzip.BestSpeed), RandomJitter(32, 0, false))
}

func Benchmark2kJitterParanoid(b *testing.B) {
	benchmark(b, false, 2048, CompressionLevel(gzip.BestSpeed), RandomJitter(32, 0, true))
}

func Benchmark2kJitterRNG(b *testing.B) {
	benchmark(b, false, 2048, CompressionLevel(gzip.BestSpeed), RandomJitter(32, -1, false))
}

func Benchmark2kZstd(b *testing.B) {
	benchmarkZstd(b, false, 2048, EnableGzip(false))
}

func Benchmark2kZstdJitter(b *testing.B) {
	benchmarkZstd(b, false, 2048, EnableGzip(false), RandomJitter(32, 0, false))
}

func Benchmark2kZstdJitterParanoid(b *testing.B) {
	benchmarkZstd(b, false, 2048, EnableGzip(false), RandomJitter(32, 0, true))
}

func Benchmark2kZstdJitterRNG(b *testing.B) {
	benchmarkZstd(b, false, 2048, EnableGzip(false), RandomJitter(32, -1, false))
}

func BenchmarkZstdHandler_S2k(b *testing.B) {
	benchmarkZstd(b, false, 2048, EnableGzip(false))
}
func BenchmarkZstdHandler_S20k(b *testing.B) {
	benchmarkZstd(b, false, 20480, EnableGzip(false))
}
func BenchmarkZstdHandler_S100k(b *testing.B) {
	benchmarkZstd(b, false, 102400, EnableGzip(false))
}
func BenchmarkZstdHandler_P2k(b *testing.B) {
	benchmarkZstd(b, true, 2048, EnableGzip(false))
}
func BenchmarkZstdHandler_P20k(b *testing.B) {
	benchmarkZstd(b, true, 20480, EnableGzip(false))
}
func BenchmarkZstdHandler_P100k(b *testing.B) {
	benchmarkZstd(b, true, 102400, EnableGzip(false))
}

// --------------------------------------------------------------------

func gzipStrLevel(s []byte, lvl int) []byte {
	var b bytes.Buffer
	w, _ := gzip.NewWriterLevel(&b, lvl)
	w.Write(s)
	w.Close()
	return b.Bytes()
}

func zstdEncode(t *testing.T, b []byte, opts ...zstd.EOption) []byte {
	t.Helper()
	var buf bytes.Buffer
	w, err := zstd.NewWriter(&buf, opts...)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := w.Write(b); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	return buf.Bytes()
}

// testBrotli stands in for a brotli encoder, which this module does not
// depend on. It writes deflate, which is enough to test the plumbing.
var testBrotli = writer.BrotliWriterFactory{
	Levels: func() (int, int) { return 0, 9 },
	New: func(w io.Writer, level int) writer.BrotliWriter {
		fw, err := flate.NewWriter(w, level)
		if err != nil {
			panic(err)
		}
		testBrotliWriters.Add(1)
		return &testBrotliWriter{fw}
	},
}

// testBrotliWriters counts the testBrotli writers that are not closed.
var testBrotliWriters atomic.Int32

type testBrotliWriter struct{ *flate.Writer }

func (w *testBrotliWriter) Close() error {
	testBrotliWriters.Add(-1)
	return w.Writer.Close()
}

// testBrotliReaders counts the newTestBrotliReader decoders that are not closed.
var testBrotliReaders atomic.Int32

// The pool lets a decoder released too early corrupt the next stream.
var testBrotliReaderPool sync.Pool

type testBrotliReader struct{ io.ReadCloser }

// newTestBrotliReader decodes testBrotli output.
func newTestBrotliReader(r io.Reader) (io.ReadCloser, error) {
	testBrotliReaders.Add(1)
	if fr, ok := testBrotliReaderPool.Get().(io.ReadCloser); ok {
		return &testBrotliReader{fr}, fr.(flate.Resetter).Reset(r, nil)
	}
	return &testBrotliReader{flate.NewReader(r)}, nil
}

func (r *testBrotliReader) Close() error {
	testBrotliReaders.Add(-1)
	testBrotliReaderPool.Put(r.ReadCloser)
	return nil
}

func testBrotliEncode(t *testing.T, b []byte) []byte {
	t.Helper()
	var buf bytes.Buffer
	w := testBrotli.New(&buf, 5)
	if _, err := w.Write(b); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	return buf.Bytes()
}

func testBrotliDecode(t *testing.T, b []byte) []byte {
	t.Helper()
	got, err := io.ReadAll(flate.NewReader(bytes.NewReader(b)))
	if err != nil {
		t.Fatal(err)
	}
	return got
}

// testOrder returns the response codings of a wrapper with these settings.
func testOrder(gzipEnabled, zstdEnabled, preferZstd bool) []encoding {
	c := &config{gzipEnabled: gzipEnabled, zstdEnabled: zstdEnabled}
	PreferZstd(preferZstd)(c)
	return c.encodingOrder()
}

func benchmark(b *testing.B, parallel bool, size int, opts ...option) {
	bin, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		b.Fatal(err)
	}

	req, _ := http.NewRequest("GET", "/whatever", nil)
	req.Header.Set("Accept-Encoding", "gzip")
	handler := newTestHandlerLevel(bin[:size], opts...)

	b.ReportAllocs()
	b.SetBytes(int64(size))
	if parallel {
		b.ResetTimer()
		b.RunParallel(func(pb *testing.PB) {
			for pb.Next() {
				runBenchmark(b, req, handler)
			}
		})
	} else {
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			runBenchmark(b, req, handler)
		}
	}
}

func benchmarkZstd(b *testing.B, parallel bool, size int, opts ...option) {
	bin, err := os.ReadFile("testdata/benchmark.json")
	if err != nil {
		b.Fatal(err)
	}

	req, _ := http.NewRequest("GET", "/whatever", nil)
	req.Header.Set("Accept-Encoding", "zstd")
	handler := newTestHandlerLevel(bin[:size], opts...)

	b.ReportAllocs()
	b.SetBytes(int64(size))
	if parallel {
		b.ResetTimer()
		b.RunParallel(func(pb *testing.PB) {
			for pb.Next() {
				runBenchmark(b, req, handler)
			}
		})
	} else {
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			runBenchmark(b, req, handler)
		}
	}
}

func runBenchmark(b *testing.B, req *http.Request, handler http.Handler) {
	res := httptest.NewRecorder()
	handler.ServeHTTP(res, req)
	if code := res.Code; code != 200 {
		b.Fatalf("Expected 200 but got %d", code)
	} else if blen := res.Body.Len(); blen < 500 {
		b.Fatalf("Expected complete response body, but got %d bytes", blen)
	}
}

func newTestHandler(body []byte) http.Handler {
	var gzBuf bytes.Buffer
	var zstdBuf bytes.Buffer
	gz := gzip.NewWriter(&gzBuf)
	gz.Write(body)
	gz.Close()
	zs, _ := zstd.NewWriter(&zstdBuf)
	zs.Write(body)
	zs.Close()
	return GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		switch r.URL.Path {
		case "/gzipped":
			// Add header. Write body as is.
			w.Header().Set("Content-Encoding", "gzip")
			w.Write(body)
		case "/zstd":
			// Add header. Write body as is.
			w.Header().Set("Content-Encoding", "zstd")
			w.Write(body)
		case "/gzipped/do":
			// Add header. Write gzipped body.
			w.Header().Set("Content-Encoding", "gzip")
			w.Write(gzBuf.Bytes())
		case "/zstd/do":
			// Add header. Write zstd body.
			w.Header().Set("Content-Encoding", "zstd")
			w.Write(zstdBuf.Bytes())
		default:
			w.Write(body)
		}
	}))
}

func newTestHandlerLevel(body []byte, opts ...option) http.Handler {
	wrapper, err := NewWrapper(opts...)
	if err != nil {
		panic(err)
	}
	return wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		switch r.URL.Path {
		case "/gzipped":
			w.Header().Set("Content-Encoding", "gzip")
			w.Write(body)
		default:
			w.Write(body)
		}
	}))
}

func TestGzipHandlerVaryReplacedByHandler(t *testing.T) {
	handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Vary", "Cookie")
		w.Write(testBody)
	}))

	req, _ := http.NewRequest("GET", "/whatever", nil)
	req.Header.Set("Accept-Encoding", "gzip")
	resp := httptest.NewRecorder()
	handler.ServeHTTP(resp, req)
	res := resp.Result()

	assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))
	assertEqual(t, []string{"Cookie", "Accept-Encoding"}, res.Header.Values("Vary"))
}

func TestGzipHandlerNilContentType(t *testing.T) {
	// This just exists to provide something for GzipHandler to wrap.
	handler := newTestHandler(testBody)

	// content-type header not set when provided nil

	req, _ := http.NewRequest("GET", "/whatever", nil)
	req.Header.Set("Accept-Encoding", "gzip")
	res := httptest.NewRecorder()
	res.Header()["Content-Type"] = nil
	handler.ServeHTTP(res, req)

	assertEqual(t, "", res.Header().Get("Content-Type"))
}

// TestZstdHandler tests basic zstd compression.
func TestZstdHandler(t *testing.T) {
	handler := newTestHandler(testBody)

	req, _ := http.NewRequest("GET", "/whatever", nil)
	req.Header.Set("Accept-Encoding", "zstd")
	res := httptest.NewRecorder()
	handler.ServeHTTP(res, req)

	assertEqual(t, http.StatusOK, res.Code)
	assertEqual(t, "zstd", res.Header().Get("Content-Encoding"))

	// Decompress and verify
	dec, err := zstd.NewReader(res.Body)
	if err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(dec)
	dec.Close()
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(testBody, got) {
		t.Errorf("response body mismatch")
	}
}

// TestZstdPreferredOverGzip tests that zstd is preferred when both are accepted with equal qvalues.
func TestZstdPreferredOverGzip(t *testing.T) {
	handler := newTestHandler(testBody)

	req, _ := http.NewRequest("GET", "/whatever", nil)
	req.Header.Set("Accept-Encoding", "gzip, zstd")
	res := httptest.NewRecorder()
	handler.ServeHTTP(res, req)

	assertEqual(t, "zstd", res.Header().Get("Content-Encoding"))
}

// TestGzipPreferredByQValue tests that gzip is used when it has higher qvalue.
func TestGzipPreferredByQValue(t *testing.T) {
	handler := newTestHandler(testBody)

	req, _ := http.NewRequest("GET", "/whatever", nil)
	req.Header.Set("Accept-Encoding", "gzip;q=1.0, zstd;q=0.5")
	res := httptest.NewRecorder()
	handler.ServeHTTP(res, req)

	assertEqual(t, "gzip", res.Header().Get("Content-Encoding"))
}

// TestDisableZstd tests that zstd can be disabled.
func TestDisableZstd(t *testing.T) {
	wrapper, err := NewWrapper(EnableZstd(false))
	if err != nil {
		t.Fatal(err)
	}
	handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write(testBody)
	}))

	req, _ := http.NewRequest("GET", "/", nil)
	req.Header.Set("Accept-Encoding", "gzip, zstd")
	res := httptest.NewRecorder()
	handler.ServeHTTP(res, req)

	assertEqual(t, "gzip", res.Header().Get("Content-Encoding"))
}

// TestDisableGzip tests that gzip can be disabled.
func TestDisableGzip(t *testing.T) {
	wrapper, err := NewWrapper(EnableGzip(false))
	if err != nil {
		t.Fatal(err)
	}
	handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write(testBody)
	}))

	req, _ := http.NewRequest("GET", "/", nil)
	req.Header.Set("Accept-Encoding", "gzip, zstd")
	res := httptest.NewRecorder()
	handler.ServeHTTP(res, req)

	assertEqual(t, "zstd", res.Header().Get("Content-Encoding"))
}

// TestZstdLevels tests zstd compression levels.
func TestZstdLevels(t *testing.T) {
	levels := []int{
		int(zstd.SpeedFastest),
		int(zstd.SpeedDefault),
		int(zstd.SpeedBetterCompression),
		int(zstd.SpeedBestCompression),
	}
	for _, level := range levels {
		t.Run(fmt.Sprintf("level-%d", level), func(t *testing.T) {
			wrapper, err := NewWrapper(EnableGzip(false), ZstdCompressionLevel(level))
			if err != nil {
				t.Fatal(err)
			}
			handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				w.Write(testBody)
			}))

			req, _ := http.NewRequest("GET", "/", nil)
			req.Header.Set("Accept-Encoding", "zstd")
			res := httptest.NewRecorder()
			handler.ServeHTTP(res, req)

			assertEqual(t, "zstd", res.Header().Get("Content-Encoding"))

			// Decompress and verify
			dec, err := zstd.NewReader(res.Body)
			if err != nil {
				t.Fatalf("zstd.NewReader failed: %v", err)
			}
			got, err := io.ReadAll(dec)
			dec.Close()
			if err != nil {
				t.Fatalf("io.ReadAll failed: %v", err)
			}
			if !bytes.Equal(testBody, got) {
				t.Errorf("response body mismatch at level %d", level)
			}
		})
	}
}

// TestPreferGzip tests that gzip is preferred when PreferZstd(false) is set.
func TestPreferGzip(t *testing.T) {
	wrapper, err := NewWrapper(PreferZstd(false))
	if err != nil {
		t.Fatal(err)
	}
	handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write(testBody)
	}))

	req, _ := http.NewRequest("GET", "/", nil)
	req.Header.Set("Accept-Encoding", "gzip, zstd")
	res := httptest.NewRecorder()
	handler.ServeHTTP(res, req)

	// With PreferZstd(false), gzip should be selected when qvalues are equal
	assertEqual(t, "gzip", res.Header().Get("Content-Encoding"))
}

// TestZstdOnlyClientGetsZstd tests that a zstd-only client gets zstd.
func TestZstdOnlyClientGetsZstd(t *testing.T) {
	handler := newTestHandler(testBody)

	req, _ := http.NewRequest("GET", "/whatever", nil)
	req.Header.Set("Accept-Encoding", "zstd")
	res := httptest.NewRecorder()
	handler.ServeHTTP(res, req)

	assertEqual(t, "zstd", res.Header().Get("Content-Encoding"))
}

// TestGzipOnlyClientGetsGzip tests that a gzip-only client gets gzip.
func TestGzipOnlyClientGetsGzip(t *testing.T) {
	handler := newTestHandler(testBody)

	req, _ := http.NewRequest("GET", "/whatever", nil)
	req.Header.Set("Accept-Encoding", "gzip")
	res := httptest.NewRecorder()
	handler.ServeHTTP(res, req)

	assertEqual(t, "gzip", res.Header().Get("Content-Encoding"))
}

// TestSelectEncodingFunction tests the selectEncoding function directly.
func TestSelectEncodingFunction(t *testing.T) {
	tests := []struct {
		name        string
		acceptEnc   string
		gzipEnabled bool
		zstdEnabled bool
		preferZstd  bool
		want        encoding
	}{
		{"no-accept-encoding", "", true, true, true, encodingNone},
		{"gzip-only-accepts-gzip", "gzip", true, true, true, encodingGzip},
		{"zstd-only-accepts-zstd", "zstd", true, true, true, encodingZstd},
		{"both-prefers-zstd", "gzip, zstd", true, true, true, encodingZstd},
		{"both-prefers-gzip", "gzip, zstd", true, true, false, encodingGzip},
		{"zstd-higher-qvalue", "gzip;q=0.5, zstd;q=1.0", true, true, false, encodingZstd},
		{"gzip-higher-qvalue", "gzip;q=1.0, zstd;q=0.5", true, true, true, encodingGzip},
		{"gzip-disabled", "gzip, zstd", false, true, true, encodingZstd},
		{"zstd-disabled", "gzip, zstd", true, false, true, encodingGzip},
		{"both-disabled", "gzip, zstd", false, false, true, encodingNone},
		{"accepts-neither", "br", true, true, true, encodingNone},
		{"wildcard-ignored-by-default", "*", true, true, true, encodingNone},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			req, _ := http.NewRequest("GET", "/", nil)
			if tt.acceptEnc != "" {
				req.Header.Set("Accept-Encoding", tt.acceptEnc)
			}
			got := selectEncoding(req, testOrder(tt.gzipEnabled, tt.zstdEnabled, tt.preferZstd), false)
			if got != tt.want {
				t.Errorf("selectEncoding() = %v, want %v", got, tt.want)
			}
		})
	}
}

func TestSelectEncodingAcceptWildcards(t *testing.T) {
	tests := []struct {
		name        string
		acceptEnc   string
		gzipEnabled bool
		zstdEnabled bool
		preferZstd  bool
		want        encoding
	}{
		{"wildcard", "*", true, true, true, encodingZstd},
		{"wildcard-prefer-gzip", "*", true, true, false, encodingGzip},
		{"wildcard-gzip-only", "*", true, false, true, encodingGzip},
		{"wildcard-refused", "*;q=0", true, true, true, encodingNone},
		{"wildcard-explicit-refusal", "*, zstd;q=0", true, true, true, encodingGzip},
		{"wildcard-explicit-refusal-first", "gzip;q=0, *", true, true, false, encodingZstd},
		{"wildcard-lower-than-listed", "*;q=0.2, gzip;q=0.5", true, true, true, encodingGzip},
		{"listed-without-wildcard", "gzip, zstd", true, true, true, encodingZstd},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			req, _ := http.NewRequest("GET", "/", nil)
			req.Header.Set("Accept-Encoding", tt.acceptEnc)
			got := selectEncoding(req, testOrder(tt.gzipEnabled, tt.zstdEnabled, tt.preferZstd), true)
			if got != tt.want {
				t.Errorf("selectEncoding() = %v, want %v", got, tt.want)
			}
		})
	}
}

// A client may split Accept-Encoding over several field lines, which means the
// same as the comma list they join to (RFC 9110, section 5.3).
func TestAcceptEncodingFieldLines(t *testing.T) {
	tests := []struct {
		name       string
		lines      []string
		preferZstd bool
		want       encoding
	}{
		{"gzip-on-second-line", []string{"deflate", "gzip"}, true, encodingGzip},
		{"zstd-on-second-line", []string{"br", "zstd"}, true, encodingZstd},
		{"both-on-own-lines-prefers-zstd", []string{"gzip", "zstd"}, true, encodingZstd},
		{"both-on-own-lines-prefers-gzip", []string{"gzip", "zstd"}, false, encodingGzip},
		{"qvalue-on-later-line", []string{"gzip;q=0.5", "zstd;q=1.0"}, false, encodingZstd},
		{"empty-first-line", []string{"", "gzip"}, true, encodingGzip},
		{"accepts-neither", []string{"br", "deflate"}, true, encodingNone},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			req, _ := http.NewRequest("GET", "/", nil)
			for _, line := range tt.lines {
				req.Header.Add("Accept-Encoding", line)
			}
			got := selectEncoding(req, testOrder(true, true, tt.preferZstd), false)
			if got != tt.want {
				t.Errorf("selectEncoding() = %v, want %v", got, tt.want)
			}
		})
	}
}

// TestAcceptEncodingFieldLinesHandler checks that a response is compressed when
// the supported coding is not on the first Accept-Encoding field line.
func TestAcceptEncodingFieldLinesHandler(t *testing.T) {
	handler := newTestHandler(testBody)

	req, _ := http.NewRequest("GET", "/whatever", nil)
	req.Header.Add("Accept-Encoding", "deflate")
	req.Header.Add("Accept-Encoding", "gzip")
	res := httptest.NewRecorder()
	handler.ServeHTTP(res, req)

	assertEqual(t, "gzip", res.Header().Get("Content-Encoding"))
	zr, err := gzip.NewReader(res.Body)
	if err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(zr)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, testBody) {
		t.Error("decompressed body differs from the original")
	}
}

func TestAcceptWildcardsOption(t *testing.T) {
	body := strings.Repeat("hello world ", 200)
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write([]byte(body))
	})
	for _, tc := range []struct {
		opts []option
		want string
	}{
		{nil, ""},
		{[]option{AcceptWildcards(true)}, "zstd"},
		{[]option{AcceptWildcards(true), PreferZstd(false)}, "gzip"},
	} {
		wrap, err := NewWrapper(tc.opts...)
		if err != nil {
			t.Fatal(err)
		}
		req := httptest.NewRequest("GET", "/", nil)
		req.Header.Set("Accept-Encoding", "*")
		rec := httptest.NewRecorder()
		wrap(h).ServeHTTP(rec, req)
		if got := rec.Header().Get("Content-Encoding"); got != tc.want {
			t.Errorf("Content-Encoding = %q, want %q", got, tc.want)
		}
	}
}

// TestZstdRandomJitter tests that RandomJitter works with zstd using skippable frames.
func TestZstdRandomJitter(t *testing.T) {
	r := httptest.NewRequest("GET", "/", nil)
	r.Header.Set("Accept-Encoding", "zstd")

	// 4KB input, incompressible to avoid compression variations.
	rng := rand.New(rand.NewSource(0))
	payload := make([]byte, 4096)
	_, err := io.ReadFull(rng, payload)
	if err != nil {
		t.Fatal(err)
	}

	// Disable gzip so we're only testing zstd
	wrapper, err := NewWrapper(RandomJitter(256, 1024, false), MinSize(10), EnableGzip(false))
	if err != nil {
		t.Fatal(err)
	}
	writePayload := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write(payload)
	})

	// Get reference without jitter
	refWrapper, _ := NewWrapper(MinSize(10), EnableGzip(false))
	refHandler := refWrapper(writePayload)
	w := httptest.NewRecorder()
	refHandler.ServeHTTP(w, r)
	result := w.Result()
	refBody, err := io.ReadAll(result.Body)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("Reference length: %d", len(refBody))

	// Get output with jitter
	handler := wrapper(writePayload)
	w = httptest.NewRecorder()
	handler.ServeHTTP(w, r)

	result = w.Result()
	b, err := io.ReadAll(result.Body)
	if err != nil {
		t.Fatal(err)
	}

	if len(refBody) >= len(b) {
		t.Fatal("padding was not applied")
	}
	t.Logf("With jitter length: %d (padding: %d)", len(b), len(b)-len(refBody))

	// Verify the output can still be decompressed
	dec, err := zstd.NewReader(bytes.NewReader(b))
	if err != nil {
		t.Fatal(err)
	}
	decoded, err := io.ReadAll(dec)
	dec.Close()
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(decoded, payload) {
		t.Error("decompressed data doesn't match original")
	}

	// Verify same input produces same jitter (content-aware)
	w = httptest.NewRecorder()
	handler.ServeHTTP(w, r)
	result = w.Result()
	b2, err := io.ReadAll(result.Body)
	if err != nil {
		t.Fatal(err)
	}
	if len(b2) != len(b) {
		t.Errorf("jitter should be deterministic for same input: got %d, want %d", len(b2), len(b))
	}

	// Verify changing content changes jitter
	payload[0]++
	w = httptest.NewRecorder()
	handler.ServeHTTP(w, r)
	result = w.Result()
	b3, err := io.ReadAll(result.Body)
	if err != nil {
		t.Fatal(err)
	}
	// Note: different content may still produce same jitter by chance,
	// but over multiple changes it should differ at least once.
	changed := len(b3) != len(b)
	for i := 0; i < 10 && !changed; i++ {
		payload[0]++
		w = httptest.NewRecorder()
		handler.ServeHTTP(w, r)
		result = w.Result()
		bx, err := io.ReadAll(result.Body)
		if err != nil {
			t.Fatal(err)
		}
		changed = len(bx) != len(b)
	}
	if !changed {
		t.Error("jitter didn't change after 10 content changes")
	}
}

// Brotli is chosen by qvalue like the other codings, and ties follow
// EncodingPreference, by default zstd, brotli, gzip.
func TestBrotliNegotiation(t *testing.T) {
	br := BrotliImplementation(testBrotli)
	for _, tc := range []struct {
		name string
		opts []option
		ae   string
		want string
	}{
		{"not configured", nil, "br", ""},
		{"not configured, preferred", []option{EncodingPreference(EncodingBrotli)}, "gzip, br", "gzip"},
		{"browser", []option{br}, "gzip, deflate, br, zstd", "zstd"},
		{"without zstd", []option{br}, "gzip, deflate, br", "br"},
		{"only", []option{br}, "br", "br"},
		{"uppercase", []option{br}, "BR", "br"},
		{"lower qvalue", []option{br}, "br;q=0.5, gzip", "gzip"},
		{"higher qvalue", []option{br}, "zstd;q=0.5, br", "br"},
		{"refused", []option{br}, "br;q=0, gzip", "gzip"},
		{"zstd disabled", []option{br, EnableZstd(false)}, "gzip, br, zstd", "br"},
		{"brotli only", []option{br, EnableGzip(false), EnableZstd(false)}, "gzip, br", "br"},
		{"PreferZstd false", []option{br, PreferZstd(false)}, "gzip, br, zstd", "br"},
		{"PreferZstd false, no br", []option{br, PreferZstd(false)}, "gzip, zstd", "gzip"},
		{"prefer brotli", []option{br, EncodingPreference(EncodingBrotli)}, "gzip, br, zstd", "br"},
		{"prefer gzip", []option{br, EncodingPreference(EncodingGzip)}, "gzip, br, zstd", "gzip"},
		{"unlisted in default order", []option{br, EncodingPreference(EncodingGzip)}, "br, zstd", "zstd"},
		{"last preference wins", []option{br, EncodingPreference(EncodingGzip), PreferZstd(true)}, "gzip, br, zstd", "zstd"},
		{"wildcard", []option{br, AcceptWildcards(true)}, "*, zstd;q=0", "br"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			handler := newTestHandlerLevel(testBody, tc.opts...)
			req, _ := http.NewRequest("GET", "/", nil)
			req.Header.Set("Accept-Encoding", tc.ae)
			res := httptest.NewRecorder()
			handler.ServeHTTP(res, req)

			assertEqual(t, tc.want, res.Header().Get("Content-Encoding"))
			assertEqual(t, int32(0), testBrotliWriters.Load())
			if tc.want == "br" {
				assertEqual(t, "Accept-Encoding", res.Header().Get("Vary"))
				assertEqual(t, "", res.Header().Get("Content-Length"))
				assertEqual(t, testBody, testBrotliDecode(t, res.Body.Bytes()))
			}
		})
	}
}

// Flush must reach the brotli writer, so a client can decode what was sent.
func TestBrotliFlush(t *testing.T) {
	wrapper, err := NewWrapper(BrotliImplementation(testBrotli))
	if err != nil {
		t.Fatal(err)
	}
	res := httptest.NewRecorder()
	handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Write(testBody)
		w.(http.Flusher).Flush()
		got := make([]byte, len(testBody))
		if _, err := io.ReadFull(flate.NewReader(bytes.NewReader(res.Body.Bytes())), got); err != nil {
			t.Fatalf("decoding flushed data: %v", err)
		}
		assertEqual(t, testBody, got)
		w.Write(testBody)
	}))
	req, _ := http.NewRequest("GET", "/", nil)
	req.Header.Set("Accept-Encoding", "br")
	handler.ServeHTTP(res, req)

	assertEqual(t, "br", res.Header().Get("Content-Encoding"))
	assertEqual(t, append(slices.Clone(testBody), testBody...), testBrotliDecode(t, res.Body.Bytes()))
	assertEqual(t, int32(0), testBrotliWriters.Load())
}

func TestBrotliValidate(t *testing.T) {
	br := BrotliImplementation(testBrotli)
	for _, tc := range []struct {
		name string
		opts []option
		ok   bool
	}{
		{"brotli only", []option{br, EnableGzip(false), EnableZstd(false)}, true},
		{"level", []option{br, BrotliCompressionLevel(9)}, true},
		{"level too high", []option{br, BrotliCompressionLevel(10)}, false},
		{"level too low", []option{br, BrotliCompressionLevel(-1)}, false},
		{"jitter", []option{br, RandomJitter(32, 0, false)}, false},
		{"jitter without brotli", []option{RandomJitter(32, 0, false)}, true},
		{"full preference", []option{EncodingPreference(EncodingBrotli, EncodingGzip, EncodingZstd)}, true},
		{"empty preference", []option{EncodingPreference()}, true},
		{"zero preference", []option{EncodingPreference(0)}, false},
		{"several codings in one", []option{EncodingPreference(EncodingGzip | EncodingZstd)}, false},
		{"unknown preference", []option{EncodingPreference(EncodingAll + 1)}, false},
		{"duplicate preference", []option{EncodingPreference(EncodingGzip, EncodingZstd, EncodingGzip)}, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := NewWrapper(tc.opts...)
			if (err == nil) != tc.ok {
				t.Errorf("got error %v, want ok=%v", err, tc.ok)
			}
		})
	}
}

// This test is an adapted version of net/http/httputil.Test1xxResponses test.
func Test1xxResponses(t *testing.T) {
	wrapper, _ := NewWrapper()
	handler := wrapper(http.HandlerFunc(
		func(w http.ResponseWriter, r *http.Request) {
			h := w.Header()
			h.Add("Link", "</style.css>; rel=preload; as=style")
			h.Add("Link", "</script.js>; rel=preload; as=script")
			w.WriteHeader(http.StatusEarlyHints)

			h.Add("Link", "</foo.js>; rel=preload; as=script")
			w.WriteHeader(http.StatusProcessing)

			w.Write(testBody)
		},
	))

	frontend := httptest.NewServer(handler)
	defer frontend.Close()
	frontendClient := frontend.Client()

	checkLinkHeaders := func(t *testing.T, expected, got []string) {
		t.Helper()

		if len(expected) != len(got) {
			t.Errorf("Expected %d link headers; got %d", len(expected), len(got))
		}

		for i := range expected {
			if i >= len(got) {
				t.Errorf("Expected %q link header; got nothing", expected[i])

				continue
			}

			if expected[i] != got[i] {
				t.Errorf("Expected %q link header; got %q", expected[i], got[i])
			}
		}
	}

	var respCounter uint8
	trace := &httptrace.ClientTrace{
		Got1xxResponse: func(code int, header textproto.MIMEHeader) error {
			switch code {
			case http.StatusEarlyHints:
				checkLinkHeaders(t, []string{"</style.css>; rel=preload; as=style", "</script.js>; rel=preload; as=script"}, header["Link"])
			case http.StatusProcessing:
				checkLinkHeaders(t, []string{"</style.css>; rel=preload; as=style", "</script.js>; rel=preload; as=script", "</foo.js>; rel=preload; as=script"}, header["Link"])
			default:
				t.Error("Unexpected 1xx response")
			}

			respCounter++

			return nil
		},
	}
	req, _ := http.NewRequestWithContext(httptrace.WithClientTrace(context.Background(), trace), "GET", frontend.URL, nil)
	req.Header.Set("Accept-Encoding", "gzip")

	res, err := frontendClient.Do(req)
	if err != nil {
		t.Fatalf("Get: %v", err)
	}

	defer res.Body.Close()

	if respCounter != 2 {
		t.Errorf("Expected 2 1xx responses; got %d", respCounter)
	}
	checkLinkHeaders(t, []string{"</style.css>; rel=preload; as=style", "</script.js>; rel=preload; as=script", "</foo.js>; rel=preload; as=script"}, res.Header["Link"])

	assertEqual(t, "gzip", res.Header.Get("Content-Encoding"))

	body, _ := io.ReadAll(res.Body)
	assertEqual(t, gzipStrLevel(testBody, gzip.DefaultCompression), body)
}

func TestContentTypeDetectWithJitter(t *testing.T) {
	t.Parallel()
	handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		content := `<!DOCTYPE html>` + strings.Repeat("foo", 400)
		w.Write([]byte(content))
	})

	for _, tc := range []struct {
		name    string
		wrapper func(http.Handler) (http.Handler, error)
	}{
		{
			name: "no wrapping",
			wrapper: func(h http.Handler) (http.Handler, error) {
				return h, nil
			},
		},
		{
			name: "default",
			wrapper: func(h http.Handler) (http.Handler, error) {
				wrapper, err := NewWrapper()
				if err != nil {
					return nil, err
				}
				return wrapper(h), nil
			},
		},
		{
			name: "jitter, default buffer",
			wrapper: func(h http.Handler) (http.Handler, error) {
				wrapper, err := NewWrapper(RandomJitter(32, 0, false))
				if err != nil {
					return nil, err
				}
				return wrapper(h), nil
			},
		},
		{
			name: "jitter, small buffer",
			wrapper: func(h http.Handler) (http.Handler, error) {
				wrapper, err := NewWrapper(RandomJitter(32, DefaultMinSize, false))
				if err != nil {
					return nil, err
				}
				return wrapper(h), nil
			},
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()

			handler, err := tc.wrapper(handler)
			assertNil(t, err)

			req, resp := httptest.NewRequest(http.MethodGet, "/", nil), httptest.NewRecorder()
			req.Header.Add("Accept-Encoding", "gzip")

			handler.ServeHTTP(resp, req)

			assertEqual(t, "text/html; charset=utf-8", resp.Header().Get("Content-Type"))
		})
	}
}

// A Content-Encoding list is in the order the codings were applied, so a
// decoder may only remove the last one. Each case below encodes testBody with
// exactly the codings it declares, and the handler decodes whatever is left,
// so a pass means the payload survived the round trip byte for byte.
func TestRequestContentEncodingOrder(t *testing.T) {
	encode := func(t *testing.T, coding string, b []byte) []byte {
		t.Helper()
		var buf bytes.Buffer
		switch coding {
		case "gzip":
			w := gzip.NewWriter(&buf)
			if _, err := w.Write(b); err != nil {
				t.Fatal(err)
			}
			if err := w.Close(); err != nil {
				t.Fatal(err)
			}
		case "deflate":
			w, err := flate.NewWriter(&buf, flate.DefaultCompression)
			if err != nil {
				t.Fatal(err)
			}
			if _, err := w.Write(b); err != nil {
				t.Fatal(err)
			}
			if err := w.Close(); err != nil {
				t.Fatal(err)
			}
		case "zstd":
			return zstdEncode(t, b)
		default:
			t.Fatalf("unknown coding %q", coding)
		}
		return buf.Bytes()
	}
	decode := func(t *testing.T, coding string, b []byte) []byte {
		t.Helper()
		switch coding {
		case "gzip":
			zr, err := gzip.NewReader(bytes.NewReader(b))
			if err != nil {
				t.Fatalf("gzip.NewReader: %v", err)
			}
			out, err := io.ReadAll(zr)
			if err != nil {
				t.Fatalf("gzip read: %v", err)
			}
			return out
		case "deflate":
			out, err := io.ReadAll(flate.NewReader(bytes.NewReader(b)))
			if err != nil {
				t.Fatalf("flate read: %v", err)
			}
			return out
		case "zstd":
			zr, err := zstd.NewReader(bytes.NewReader(b))
			if err != nil {
				t.Fatalf("zstd.NewReader: %v", err)
			}
			defer zr.Close()
			out, err := io.ReadAll(zr)
			if err != nil {
				t.Fatalf("zstd read: %v", err)
			}
			return out
		}
		t.Fatalf("unknown coding %q", coding)
		return nil
	}

	for _, tc := range []struct {
		name string
		// sent is one entry per Content-Encoding field line; a line may itself
		// hold a comma list. Both spellings mean the same list.
		sent    []string
		applied []string
		wantCE  []string
	}{
		{"single gzip", []string{"gzip"}, []string{"gzip"}, nil},
		{"gzip twice", []string{"gzip, gzip"}, []string{"gzip", "gzip"}, []string{"gzip"}},
		{"gzip outermost", []string{"deflate, gzip"}, []string{"deflate", "gzip"}, []string{"deflate"}},
		{"gzip not outermost", []string{"gzip, deflate"}, []string{"gzip", "deflate"}, []string{"gzip, deflate"}},
		{"three codings", []string{"deflate, gzip, gzip"}, []string{"deflate", "gzip", "gzip"}, []string{"deflate, gzip"}},
		{"split lines, gzip outermost", []string{"deflate", "gzip"}, []string{"deflate", "gzip"}, []string{"deflate"}},
		{"split lines, gzip not outermost", []string{"gzip", "deflate"}, []string{"gzip", "deflate"}, []string{"gzip", "deflate"}},
		{"single zstd", []string{"zstd"}, []string{"zstd"}, nil},
		{"zstd uppercase", []string{"ZSTD"}, []string{"zstd"}, nil},
		{"zstd outermost", []string{"gzip, zstd"}, []string{"gzip", "zstd"}, []string{"gzip"}},
		{"gzip over zstd", []string{"zstd, gzip"}, []string{"zstd", "gzip"}, []string{"zstd"}},
		{"zstd not outermost", []string{"zstd, deflate"}, []string{"zstd", "deflate"}, []string{"zstd, deflate"}},
		{"split lines, zstd outermost", []string{"deflate", "zstd"}, []string{"deflate", "zstd"}, []string{"deflate"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			body := testBody
			for _, coding := range tc.applied {
				body = encode(t, coding, body)
			}

			var gotCE []string
			var gotBody []byte
			var gotLen int64
			var gotCL string
			var readErr error
			wrapper, err := NewWrapper(AllowCompressedRequests(true), AcceptRequestEncodings(EncodingAll))
			if err != nil {
				t.Fatal(err)
			}
			handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				gotCE = r.Header.Values("Content-Encoding")
				gotLen, gotCL = r.ContentLength, r.Header.Get("Content-Length")
				gotBody, readErr = io.ReadAll(r.Body)
			}))

			req, _ := http.NewRequest("POST", "/whatever", bytes.NewReader(body))
			for _, line := range tc.sent {
				req.Header.Add("Content-Encoding", line)
			}
			req.Header.Set("Content-Length", strconv.Itoa(len(body)))
			handler.ServeHTTP(httptest.NewRecorder(), req)
			if readErr != nil {
				t.Fatalf("reading the request body: %v", readErr)
			}
			assertEqual(t, tc.wantCE, gotCE)

			// A decoded body has no known length; one passed through keeps its own.
			wantLen, wantCL := int64(len(body)), strconv.Itoa(len(body))
			if !slices.Equal(tc.wantCE, tc.sent) {
				wantLen, wantCL = -1, ""
			}
			assertEqual(t, wantLen, gotLen)
			assertEqual(t, wantCL, gotCL)

			// Undo what the handler was told is still applied, outermost first.
			var left []string
			for _, line := range gotCE {
				for coding := range strings.SplitSeq(line, ",") {
					left = append(left, strings.TrimSpace(coding))
				}
			}
			for _, l := range slices.Backward(left) {
				gotBody = decode(t, l, gotBody)
			}
			assertEqual(t, testBody, gotBody)
		})
	}
}

// zstd request bodies are decoded with the 8 MiB window limit RFC 9659 sets
// for the zstd content coding.
func TestRequestZstd(t *testing.T) {
	// The encoder shrinks the window of a small frame, so use one larger than a block.
	big := bytes.Repeat(testBody, 1<<20/len(testBody)+1)
	for _, tc := range []struct {
		name    string
		body    []byte
		want    []byte
		wantErr error
	}{
		{"small", zstdEncode(t, []byte("hello")), []byte("hello"), nil},
		{"empty", zstdEncode(t, nil), []byte{}, nil},
		{"8 MiB window", zstdEncode(t, big, zstd.WithWindowSize(8<<20)), big, nil},
		{"16 MiB window", zstdEncode(t, big, zstd.WithWindowSize(16<<20)), nil, zstd.ErrWindowSizeExceeded},
		{"not zstd", testBody, nil, zstd.ErrMagicMismatch},
	} {
		t.Run(tc.name, func(t *testing.T) {
			wrapper, err := NewWrapper(AllowCompressedRequests(true), AcceptRequestEncodings(EncodingAll))
			if err != nil {
				t.Fatal(err)
			}
			// Run twice so the second request may get a pooled decoder.
			for range 2 {
				var got []byte
				var readErr error
				handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					got, readErr = io.ReadAll(r.Body)
				}))
				req, _ := http.NewRequest("POST", "/whatever", bytes.NewReader(tc.body))
				req.Header.Set("Content-Encoding", "zstd")
				handler.ServeHTTP(httptest.NewRecorder(), req)
				if !errors.Is(readErr, tc.wantErr) {
					t.Fatalf("got error %v, want %v", readErr, tc.wantErr)
				}
				if tc.wantErr == nil {
					assertEqual(t, tc.want, got)
				}
			}
		})
	}
}

// AcceptRequestEncodings selects the request codings that are decoded;
// requests with other codings reach the handler unchanged.
func TestAcceptRequestEncodings(t *testing.T) {
	bodies := map[string][]byte{
		"gzip": gzipStrLevel(testBody, gzip.DefaultCompression),
		"zstd": zstdEncode(t, testBody),
		"br":   testBrotliEncode(t, testBody),
	}
	brDec := BrotliRequestDecoder(newTestBrotliReader)

	for _, tc := range []struct {
		name    string
		opts    []option
		decoded []string
	}{
		{"default", nil, []string{"gzip"}},
		{"all", []option{AcceptRequestEncodings(EncodingAll)}, []string{"gzip", "zstd"}},
		{"gzip only", []option{AcceptRequestEncodings(EncodingGzip)}, []string{"gzip"}},
		{"zstd only", []option{AcceptRequestEncodings(EncodingZstd)}, []string{"zstd"}},
		{"none", []option{AcceptRequestEncodings(0)}, nil},
		// EnableGzip and EnableZstd only affect responses.
		{"gzip responses disabled", []option{EnableGzip(false), AcceptRequestEncodings(EncodingAll)}, []string{"gzip", "zstd"}},
		{"zstd responses disabled", []option{EnableZstd(false), AcceptRequestEncodings(EncodingAll)}, []string{"gzip", "zstd"}},
		// Brotli needs both the coding and a decoder.
		{"brotli decoder", []option{brDec}, []string{"gzip"}},
		{"all with brotli decoder", []option{brDec, AcceptRequestEncodings(EncodingAll)}, []string{"gzip", "zstd", "br"}},
		{"brotli only", []option{brDec, AcceptRequestEncodings(EncodingBrotli)}, []string{"br"}},
		{"brotli without decoder", []option{AcceptRequestEncodings(EncodingBrotli)}, nil},
	} {
		wrapper, err := NewWrapper(append(tc.opts, AllowCompressedRequests(true))...)
		if err != nil {
			t.Fatal(err)
		}
		for _, coding := range []string{"gzip", "zstd", "br"} {
			t.Run(tc.name+"/"+coding, func(t *testing.T) {
				var gotCE string
				var got []byte
				var readErr error
				handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					gotCE = r.Header.Get("Content-Encoding")
					got, readErr = io.ReadAll(r.Body)
				}))
				req, _ := http.NewRequest("POST", "/whatever", bytes.NewReader(bodies[coding]))
				req.Header.Set("Content-Encoding", coding)
				handler.ServeHTTP(httptest.NewRecorder(), req)
				if readErr != nil {
					t.Fatal(readErr)
				}
				if slices.Contains(tc.decoded, coding) {
					assertEqual(t, "", gotCE)
					assertEqual(t, testBody, got)
				} else {
					assertEqual(t, coding, gotCE)
					assertEqual(t, bodies[coding], got)
				}
				assertEqual(t, int32(0), testBrotliReaders.Load())
			})
		}
	}

	if _, err := NewWrapper(AcceptRequestEncodings(EncodingAll + 1)); err == nil {
		t.Error("NewWrapper accepted an unknown request encoding")
	}
}

// A handler that reads only part of a compressed request body gets its decoder
// released when it returns, while the original body is left for net/http.
func TestRequestDecoderReleased(t *testing.T) {
	bodies := map[string][]byte{
		"gzip": gzipStrLevel(testBody, gzip.DefaultCompression),
		"zstd": zstdEncode(t, testBody),
		"br":   testBrotliEncode(t, testBody),
	}
	wrapper, err := NewWrapper(AllowCompressedRequests(true), AcceptRequestEncodings(EncodingAll), BrotliRequestDecoder(newTestBrotliReader))
	if err != nil {
		t.Fatal(err)
	}
	for coding, body := range bodies {
		t.Run(coding, func(t *testing.T) {
			var decoded io.Reader
			handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				decoded = r.Body
				if _, err := r.Body.Read(make([]byte, 1)); err != nil {
					t.Error(err)
				}
			}))
			orig := &closeTracker{Reader: bytes.NewReader(body)}
			req, _ := http.NewRequest("POST", "/whatever", nil)
			req.Body = orig
			req.Header.Set("Content-Encoding", coding)
			handler.ServeHTTP(httptest.NewRecorder(), req)
			if _, err := decoded.Read(make([]byte, 1)); err != errReadOnClosedBody {
				t.Errorf("Read after the handler returned: got %v, want %v", err, errReadOnClosedBody)
			}
			if orig.closed {
				t.Error("original body was closed")
			}
			assertEqual(t, int32(0), testBrotliReaders.Load())
		})
	}
}

// A compressed request that net/http gave http.NoBody reads as empty.
func TestRequestNoBody(t *testing.T) {
	wrapper, err := NewWrapper(AllowCompressedRequests(true), AcceptRequestEncodings(EncodingAll), BrotliRequestDecoder(newTestBrotliReader))
	if err != nil {
		t.Fatal(err)
	}
	for _, coding := range []string{"gzip", "zstd", "br"} {
		t.Run(coding, func(t *testing.T) {
			var got []byte
			readErr := errors.New("not called")
			handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				got, readErr = io.ReadAll(r.Body)
			}))
			req, _ := http.NewRequest("POST", "/whatever", http.NoBody)
			req.Header.Set("Content-Encoding", coding)
			handler.ServeHTTP(httptest.NewRecorder(), req)
			if readErr != nil || len(got) != 0 {
				t.Errorf("got %d bytes, %v", len(got), readErr)
			}
			assertEqual(t, int32(0), testBrotliReaders.Load())
		})
	}
}

type closeTracker struct {
	io.Reader
	closed bool
}

func (c *closeTracker) Close() error {
	c.closed = true
	return nil
}

// A buffered write must commit the same status as an immediate net/http write.
func TestWriteCommitsStatus(t *testing.T) {
	for _, encoding := range []string{"identity", "gzip", "zstd"} {
		for _, size := range []int{0, 3, DefaultMinSize + 1} {
			for _, initial := range []int{0, http.StatusCreated} {
				t.Run(fmt.Sprintf("%s/size=%d/status=%d", encoding, size, initial), func(t *testing.T) {
					body := strings.Repeat("x", size)
					handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
						if initial != 0 {
							w.WriteHeader(initial)
						}
						if _, err := io.WriteString(w, body); err != nil {
							t.Fatal(err)
						}
						w.WriteHeader(http.StatusInternalServerError)
					}))
					r := httptest.NewRequest(http.MethodGet, "/", nil)
					r.Header.Set(acceptEncoding, encoding)
					w := httptest.NewRecorder()
					handler.ServeHTTP(w, r)
					want := initial
					if want == 0 {
						want = http.StatusOK
					}
					assertEqual(t, want, w.Result().StatusCode)
					var reader io.Reader = w.Body
					switch w.Header().Get(contentEncoding) {
					case "gzip":
						gz, err := gzip.NewReader(w.Body)
						if err != nil {
							t.Fatal(err)
						}
						defer gz.Close()
						reader = gz
					case "zstd":
						zr, err := zstd.NewReader(w.Body)
						if err != nil {
							t.Fatal(err)
						}
						defer zr.Close()
						reader = zr
					}
					got, err := io.ReadAll(reader)
					if err != nil {
						t.Fatal(err)
					}
					assertEqual(t, body, string(got))
				})
			}
		}
	}
}

type statusRecordingWriter struct {
	*httptest.ResponseRecorder
	statuses []int
	hints    http.Header
}

func (w *statusRecordingWriter) WriteHeader(code int) {
	w.statuses = append(w.statuses, code)
	if code == http.StatusEarlyHints {
		w.hints = w.Header().Clone()
	}
	if code >= 200 {
		w.ResponseRecorder.WriteHeader(code)
	}
}

func TestNoCompressionEarlyHints(t *testing.T) {
	for _, encoding := range []string{"gzip", "identity"} {
		t.Run(encoding, func(t *testing.T) {
			handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				if encoding == "gzip" {
					w.Header().Set(HeaderNoCompression, "1")
				}
				w.Header().Set("Link", "</style.css>; rel=preload")
				w.WriteHeader(http.StatusEarlyHints)
				if encoding == "identity" {
					w.Header().Set(HeaderNoCompression, "1")
				}
				w.Write(testBody)
			}))
			req := httptest.NewRequest(http.MethodGet, "/", nil)
			req.Header.Set(acceptEncoding, encoding)
			w := &statusRecordingWriter{ResponseRecorder: httptest.NewRecorder()}
			handler.ServeHTTP(w, req)

			assertEqual(t, "</style.css>; rel=preload", w.hints.Get("Link"))
			_, ok := w.hints[HeaderNoCompression]
			assertEqual(t, false, ok)
			res := w.Result()
			_, ok = res.Header[HeaderNoCompression]
			assertEqual(t, false, ok)
			assertEqual(t, "", res.Header.Get(contentEncoding))
			assertEqual(t, testBody, w.Body.Bytes())
		})
	}
}

func TestWriteHeaderAfterFinalStatus(t *testing.T) {
	for _, encoding := range []string{"gzip", "zstd"} {
		for _, size := range []int{0, 3, DefaultMinSize + 1} {
			for _, explicit := range []bool{false, true} {
				t.Run(fmt.Sprintf("%s/size=%d/explicit=%t", encoding, size, explicit), func(t *testing.T) {
					handler := GzipHandler(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
						w.WriteHeader(http.StatusEarlyHints)
						if explicit {
							w.WriteHeader(http.StatusCreated)
						}
						if _, err := io.WriteString(w, strings.Repeat("x", size)); err != nil {
							t.Fatal(err)
						}
						w.WriteHeader(http.StatusProcessing)
						w.WriteHeader(http.StatusInternalServerError)
					}))
					r := httptest.NewRequest(http.MethodGet, "/", nil)
					r.Header.Set(acceptEncoding, encoding)
					w := &statusRecordingWriter{ResponseRecorder: httptest.NewRecorder()}
					handler.ServeHTTP(w, r)
					want := http.StatusOK
					if explicit {
						want = http.StatusCreated
					}
					assertEqual(t, []int{http.StatusEarlyHints, want}, w.statuses)
				})
			}
		}
	}
}

func TestEmptyFirstWriteCompressesSubsequentWrites(t *testing.T) {
	payload := strings.Repeat("hello world, compress me! ", 100)

	cases := []struct {
		name              string
		opts              []option
		setContentLength  bool
		emptyWritesBefore int
		flushAfterEmpty   bool
		checkJitter       bool
		skipBrotli        bool
	}{
		{
			name:              "content_length",
			setContentLength:  true,
			emptyWritesBefore: 1,
		},
		{
			name:              "content_length_repeated_empty",
			setContentLength:  true,
			emptyWritesBefore: 2,
		},
		{
			name:              "min_size_zero",
			opts:              []option{MinSize(0)},
			emptyWritesBefore: 1,
		},
		{
			name:              "content_length_flush_after_empty",
			setContentLength:  true,
			emptyWritesBefore: 1,
			flushAfterEmpty:   true,
		},
		{
			name:              "content_length_random_jitter",
			opts:              []option{RandomJitter(32, -1, false)},
			setContentLength:  true,
			emptyWritesBefore: 1,
			checkJitter:       true,
			skipBrotli:        true,
		},
	}

	for _, enc := range []string{"gzip", "zstd", "br"} {
		for _, tc := range cases {
			if enc == "br" && tc.skipBrotli {
				continue
			}
			t.Run(enc+"/"+tc.name, func(t *testing.T) {
				opts := append([]option(nil), tc.opts...)
				if enc == "br" {
					opts = append(opts, BrotliImplementation(testBrotli))
				}
				wrapper, err := NewWrapper(opts...)
				if err != nil {
					t.Fatal(err)
				}
				handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					w.Header().Set("Content-Type", "text/plain")
					if tc.setContentLength {
						w.Header().Set("Content-Length", strconv.Itoa(len(payload)))
					}
					for range tc.emptyWritesBefore {
						n, err := w.Write(nil)
						if err != nil {
							t.Fatalf("empty Write failed: %v", err)
						}
						assertEqual(t, 0, n)
					}
					if tc.flushAfterEmpty {
						if err := http.NewResponseController(w).Flush(); err != nil {
							t.Fatalf("Flush after empty Write failed: %v", err)
						}
					}
					n, err := io.WriteString(w, payload)
					if err != nil {
						t.Fatalf("payload Write failed: %v", err)
					}
					assertEqual(t, len(payload), n)
				}))

				req := httptest.NewRequest(http.MethodGet, "/", nil)
				req.Header.Set(acceptEncoding, enc)
				rec := httptest.NewRecorder()
				handler.ServeHTTP(rec, req)

				res := rec.Result()
				defer res.Body.Close()
				assertEqual(t, http.StatusOK, res.StatusCode)
				assertEqual(t, enc, res.Header.Get(contentEncoding))
				assertEqual(t, "", res.Header.Get(contentLength))

				raw, err := io.ReadAll(res.Body)
				if err != nil {
					t.Fatalf("reading raw body failed: %v", err)
				}
				var got []byte
				switch enc {
				case "gzip":
					gr, err := gzip.NewReader(bytes.NewReader(raw))
					if err != nil {
						t.Fatalf("gzip.NewReader failed: %v", err)
					}
					defer gr.Close()
					if tc.checkJitter && len(gr.Comment) == 0 {
						t.Fatal("expected non-empty gzip jitter comment")
					}
					got, err = io.ReadAll(gr)
					if err != nil {
						t.Fatalf("gzip ReadAll failed: %v", err)
					}
				case "zstd":
					if tc.checkJitter && !bytes.Contains(raw, []byte{0x50, 0x2a, 0x4d, 0x18}) {
						t.Fatal("expected zstd skippable jitter frame")
					}
					zr, err := zstd.NewReader(bytes.NewReader(raw))
					if err != nil {
						t.Fatalf("zstd.NewReader failed: %v", err)
					}
					defer zr.Close()
					got, err = io.ReadAll(zr)
					if err != nil {
						t.Fatalf("zstd ReadAll failed: %v", err)
					}
				case "br":
					got = testBrotliDecode(t, raw)
				}
				assertEqual(t, payload, string(got))
			})
		}
	}

	// Verify FlushError after an empty Write remains a no-op before any body bytes are written.
	flushErr := errors.New("flush failed")
	for _, enc := range []string{"gzip", "zstd", "br"} {
		for _, tc := range []struct {
			name string
			rw   func() http.ResponseWriter
		}{
			{name: "no_flusher", rw: func() http.ResponseWriter { return &noFlushWriter{header: http.Header{}} }},
			{name: "flush_error", rw: func() http.ResponseWriter {
				return &flushErrorWriter{noFlushWriter: noFlushWriter{header: http.Header{}}, flushErr: flushErr}
			}},
		} {
			t.Run("empty_flush/"+enc+"/"+tc.name, func(t *testing.T) {
				var opts []option
				opts = append(opts, MinSize(0))
				if enc == "br" {
					opts = append(opts, BrotliImplementation(testBrotli))
				}
				wrapper, err := NewWrapper(opts...)
				if err != nil {
					t.Fatal(err)
				}
				var gotFlushErr error
				handler := wrapper(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					w.Header().Set("Content-Type", "text/plain")
					if _, err := w.Write(nil); err != nil {
						t.Fatalf("empty Write failed: %v", err)
					}
					gotFlushErr = http.NewResponseController(w).Flush()
				}))
				req := httptest.NewRequest(http.MethodGet, "/", nil)
				req.Header.Set(acceptEncoding, enc)
				handler.ServeHTTP(tc.rw(), req)
				if gotFlushErr != nil {
					t.Fatalf("expected nil FlushError after empty Write, got %v", gotFlushErr)
				}
			})
		}
	}
}
