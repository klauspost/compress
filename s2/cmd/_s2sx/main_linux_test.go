package main

import (
	"bytes"
	"context"
	"errors"
	"io"
	"net"
	"os"
	"os/exec"
	"os/signal"
	"runtime"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/klauspost/compress/s2"
)

func TestStdinProcess(t *testing.T) {
	if os.Getenv("S2SX_TEST_PROCESS") != "1" {
		return
	}
	if s := os.Getenv("S2SX_TEST_FSIZE"); s != "" {
		n, err := strconv.ParseUint(s, 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		// Let the write return EFBIG instead of terminating the child.
		signal.Ignore(syscall.SIGXFSZ)
		if err := syscall.Setrlimit(syscall.RLIMIT_FSIZE, &syscall.Rlimit{Cur: n, Max: n}); err != nil {
			t.Fatal(err)
		}
	}
	os.Args = []string{"s2sx", "-cpu=" + os.Getenv("S2SX_TEST_CPU"), "-"}
	main()
	os.Exit(0)
}

func stdinCommand(t *testing.T, cpu string) *exec.Cmd {
	t.Helper()
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	t.Cleanup(cancel)
	cmd := exec.CommandContext(ctx, os.Args[0], "-test.run=^TestStdinProcess$")
	cmd.Env = append(os.Environ(), "S2SX_TEST_PROCESS=1", "S2SX_TEST_CPU="+cpu)
	return cmd
}

func stdinPrefix(t *testing.T) []byte {
	t.Helper()
	b, err := embeddedFiles.ReadFile("sfx-exe/" + runtime.GOOS + "-" + runtime.GOARCH + ".s2")
	if err != nil {
		t.Fatal(err)
	}
	b, err = io.ReadAll(s2.NewReader(bytes.NewReader(b)))
	if err != nil {
		t.Fatal(err)
	}
	return append(b, byte(opUnpack))
}

func TestStdinErrors(t *testing.T) {
	prefix := stdinPrefix(t)
	for _, tc := range []struct {
		cpu    string
		header string
	}{
		{cpu: "1"},
		{cpu: "2", header: "\xff\x06\x00\x00S2sTwO"},
	} {
		t.Run("write/cpu="+tc.cpu, func(t *testing.T) {
			// The concurrent writer can finish writing the payload in Close.
			want := append(bytes.Clone(prefix), tc.header...)
			out, err := os.CreateTemp(t.TempDir(), "stdout")
			if err != nil {
				t.Fatal(err)
			}
			defer out.Close()
			cmd := stdinCommand(t, tc.cpu)
			cmd.Env = append(cmd.Env, "S2SX_TEST_FSIZE="+strconv.Itoa(len(want)))
			cmd.Stdin = strings.NewReader("abcdef")
			cmd.Stdout = out
			var stderr bytes.Buffer
			cmd.Stderr = &stderr
			err = cmd.Run()
			got, readErr := os.ReadFile(out.Name())
			if readErr != nil {
				t.Fatal(readErr)
			}
			if !bytes.Equal(got, want) || !strings.Contains(stderr.String(), "file too large") {
				t.Fatalf("payload write fault not reached: bytes=%d, stderr=%q, err=%v", len(got), &stderr, err)
			}
			if err == nil {
				t.Errorf("stdin returned success after output failure; stderr=%q", &stderr)
			} else if ee := new(exec.ExitError); !errors.As(err, &ee) || ee.ExitCode() != 2 {
				t.Fatalf("unexpected process failure: %v; stderr=%q", err, &stderr)
			}
		})
	}

	t.Run("read", func(t *testing.T) {
		listener, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
		if err != nil {
			t.Fatal(err)
		}
		defer listener.Close()
		sender, err := net.DialTCP("tcp4", nil, listener.Addr().(*net.TCPAddr))
		if err != nil {
			t.Fatal(err)
		}
		defer sender.Close()
		receiver, err := listener.AcceptTCP()
		if err != nil {
			t.Fatal(err)
		}
		defer receiver.Close()
		in, err := receiver.File()
		if err != nil {
			t.Fatal(err)
		}
		defer in.Close()
		if _, err := sender.Write([]byte("abcdef")); err != nil {
			t.Fatal(err)
		}
		if err := sender.SetLinger(0); err != nil {
			t.Fatal(err)
		}
		if err := sender.Close(); err != nil {
			t.Fatal(err)
		}
		cmd := stdinCommand(t, "2")
		cmd.Stdin = in
		var out, stderr bytes.Buffer
		cmd.Stdout, cmd.Stderr = &out, &stderr
		err = cmd.Run()
		// Two reports distinguish ReadFrom/Close from the initial sniff's error.
		if !bytes.Equal(out.Bytes(), prefix) || strings.Count(stderr.String(), "connection reset by peer") != 2 {
			t.Fatalf("stdin read fault not reached: bytes=%d, stderr=%q, err=%v", out.Len(), &stderr, err)
		}
		if err == nil {
			t.Errorf("stdin returned success after read failure; stderr=%q", &stderr)
		} else if ee := new(exec.ExitError); !errors.As(err, &ee) || ee.ExitCode() != 2 {
			t.Fatalf("unexpected process failure: %v; stderr=%q", err, &stderr)
		}
	})
}

func TestStdinSuccess(t *testing.T) {
	prefix := stdinPrefix(t)
	payload := []byte("abcdef")
	inputs := map[string][]byte{"raw": payload}
	for _, snappy := range []bool{false, true} {
		var b bytes.Buffer
		var opts []s2.WriterOption
		if snappy {
			opts = append(opts, s2.WriterSnappyCompat())
		}
		w := s2.NewWriter(&b, opts...)
		if _, err := w.Write(payload); err != nil {
			t.Fatal(err)
		}
		if err := w.Close(); err != nil {
			t.Fatal(err)
		}
		name := "s2"
		if snappy {
			name = "snappy"
		}
		inputs[name] = b.Bytes()
	}
	for name, input := range inputs {
		for _, cpu := range []string{"1", "2"} {
			t.Run(name+"/cpu="+cpu, func(t *testing.T) {
				cmd := stdinCommand(t, cpu)
				cmd.Stdin = bytes.NewReader(input)
				var out, stderr bytes.Buffer
				cmd.Stdout, cmd.Stderr = &out, &stderr
				if err := cmd.Run(); err != nil {
					t.Fatalf("stdin compression: %v; stderr=%q", err, &stderr)
				}
				if stderr.Len() != 0 || !bytes.HasPrefix(out.Bytes(), prefix) {
					t.Fatalf("unexpected archive prefix or diagnostics: stderr=%q", &stderr)
				}
				got, err := io.ReadAll(s2.NewReader(bytes.NewReader(out.Bytes()[len(prefix):])))
				if err != nil || !bytes.Equal(got, payload) {
					t.Fatalf("decoded stdin = %q, %v; want %q", got, err, payload)
				}
			})
		}
	}
}
