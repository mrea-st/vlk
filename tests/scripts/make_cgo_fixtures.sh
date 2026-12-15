#!/bin/sh
# Go calling C through cgo, with debug information and without symbols.
# The package is built from a fixed directory, so the paths the debug
# information keeps do not depend on the checkout.
set -eu
root=$(pwd)
out=tests/data/cgo
build=/tmp/vlk-cgo
mkdir -p "$out"
rm -rf "$build"
cp -R tests/cases/cgo "$build"
cd "$build"
GO111MODULE=off CGO_ENABLED=1 CC=gcc GOOS=linux GOARCH=amd64 \
    go build -trimpath -o "$root/$out/cgo_probe" .
GO111MODULE=off CGO_ENABLED=1 CC=gcc GOOS=linux GOARCH=amd64 \
    go build -trimpath -ldflags "-s -w" -o "$root/$out/cgo_probe_stripped" .
cd "$root"
rm -rf "$build"
