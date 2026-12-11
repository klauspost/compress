module github.com/klauspost/compress/gzhttp/_brotli

go 1.25

require (
	github.com/andybalholm/brotli v1.3.0
	github.com/klauspost/compress v1.18.0
)

replace github.com/klauspost/compress => ../..
