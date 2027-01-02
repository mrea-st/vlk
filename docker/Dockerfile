# Canonical test environment: pinned toolchain versions on x86-64 Linux.
#
#   docker compose run --rm check          # via compose.yml
#   docker build -t vlk-canonical docker  # direct build
#
# The stage `tests` is what the tests need, which CI pulls for each of its jobs. The last
# stage adds the older compilers that build the fixtures.
#
# Toolchain versions are pinned with ARGs. To change them, override build.args
# in compose.yml and put the actual versions recorded in
# the output of the compiler version commands in the commit message.
ARG UBUNTU_VERSION=24.04
ARG UV_VERSION=0.14.0
FROM ghcr.io/astral-sh/uv:${UV_VERSION} AS uv
FROM ubuntu:${UBUNTU_VERSION} AS tests

COPY --from=uv /uv /usr/local/bin/uv

ARG DEBIAN_FRONTEND=noninteractive
# Pinned versions (overridable from compose.yml). LLVM_MAJOR is the LLVM whose tools come
# first on PATH, which the tests use, and which the reference image takes from apt.llvm.org.
ARG LLVM_MAJOR=23
ARG RUST_VERSION=1.101.0
ARG GO_VERSION=1.23.4
ARG SIGNATURE_BUILD=0

# Release repositories retain the compiler package versions in the manifests.
RUN if [ "$SIGNATURE_BUILD" = 1 ]; then \
      rm /etc/apt/sources.list.d/ubuntu.sources \
      && printf 'deb http://archive.ubuntu.com/ubuntu resolute main universe\n' > /etc/apt/sources.list; \
    fi

RUN apt-get update \
 && apt-get install -y --no-install-recommends \
      build-essential pkg-config ca-certificates curl xz-utils git python3 \
      mingw-w64 gcc-aarch64-linux-gnu libc6-dev-arm64-cross \
      gcc-arm-linux-gnueabihf libc6-dev-armhf-cross libc6-dev-i386 \
      unzip \
 && rm -rf /var/lib/apt/lists/*

# Keep clang/lld/llvm on the same major version. llvm-strip and llvm-objcopy
# ship in llvm-<major>, so its bin directory goes first on PATH.
RUN apt-get update \
 && if [ "$SIGNATURE_BUILD" != 1 ]; then \
      apt-get install -y --no-install-recommends gnupg \
      && curl --retry 5 -fsSL https://apt.llvm.org/llvm-snapshot.gpg.key | gpg --dearmor -o /usr/share/keyrings/llvm.gpg \
      && echo "deb [signed-by=/usr/share/keyrings/llvm.gpg] http://apt.llvm.org/noble/ llvm-toolchain-noble-${LLVM_MAJOR} main" \
           > /etc/apt/sources.list.d/llvm.list \
      && apt-get update \
      && apt-get install -y --no-install-recommends libclang-rt-${LLVM_MAJOR}-dev lib32gcc-13-dev; \
    fi \
 && apt-get install -y --no-install-recommends clang-${LLVM_MAJOR} lld-${LLVM_MAJOR} llvm-${LLVM_MAJOR} \
 && rm -rf /var/lib/apt/lists/*

ENV PATH=/usr/lib/llvm-${LLVM_MAJOR}/bin:/usr/local/bin:/usr/local/go/bin:/root/.cargo/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin

# Unversioned names so `which` finds them; the tests look tools up by these names.
RUN for tool in clang clang++ ld.lld lld-link llvm-strip llvm-objcopy llvm-ar llvm-nm; do \
      target=/usr/lib/llvm-${LLVM_MAJOR}/bin/$tool; \
      [ -x "$target" ] && ln -sf "$target" "/usr/local/bin/$tool"; \
    done

RUN curl --retry 5 --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs \
      | sh -s -- -y --no-modify-path --profile minimal --default-toolchain ${RUST_VERSION} \
         --component rustfmt,clippy \
 && rustc --version && cargo --version

RUN if [ "$SIGNATURE_BUILD" != 1 ]; then \
      curl --retry 5 -fsSL "https://go.dev/dl/go${GO_VERSION}.linux-amd64.tar.gz" \
        | tar -C /usr/local -xz \
      && go version; \
    fi

# The signature corpus records a separate compiler matrix in its manifests.
RUN if [ "$SIGNATURE_BUILD" = 1 ]; then \
      apt-get update \
      && apt-get install -y --no-install-recommends \
           lib32gcc-15-dev cmake perl python3-venv \
      && uv pip install --python /usr/bin/python3 --break-system-packages jinja2==3.1.6 jsonschema==4.26.0 \
      && rustup component add rust-src rust-docs \
      && rustup target add aarch64-unknown-linux-gnu i686-unknown-linux-gnu armv7-unknown-linux-gnueabihf \
      && rm -rf /var/lib/apt/lists/*; \
    fi

ARG UV_VERSION
RUN apt-get update \
 && apt-get install -y --no-install-recommends zlib1g-dev \
 && rm -rf /var/lib/apt/lists/* \
 && if [ "$SIGNATURE_BUILD" = 1 ]; then \
      curl --retry 5 -fsSL "https://github.com/astral-sh/uv/releases/download/${UV_VERSION}/uv-x86_64-unknown-linux-gnu.tar.gz" -o /tmp/uv.tar.gz \
      && printf 'f68d291c75783122dad58ab77def0e13f3233f358731db5d6d7e8715603b928f  /tmp/uv.tar.gz\n' | sha256sum -c - \
      && tar -xzf /tmp/uv.tar.gz --strip-components=1 -C /usr/local/bin uv-x86_64-unknown-linux-gnu/uv \
      && rm /tmp/uv.tar.gz; \
    fi

# UPX packs the fixtures in tests/data/upx, and the tests pack some themselves.
ARG UPX_VERSION=4.2.4
ARG UPX_SHA256=75cab4e57ab72fb4585ee45ff36388d280c7afd72aa03e8d4b9c3cbddb474193
RUN if [ "$SIGNATURE_BUILD" != 1 ]; then \
      curl --retry 5 -fsSLo /tmp/upx.tar.xz "https://github.com/upx/upx/releases/download/v${UPX_VERSION}/upx-${UPX_VERSION}-amd64_linux.tar.xz" \
      && printf '%s  /tmp/upx.tar.xz\n' "${UPX_SHA256}" | sha256sum -c - \
      && tar -C /usr/local/bin --strip-components=1 -xJf /tmp/upx.tar.xz "upx-${UPX_VERSION}-amd64_linux/upx" \
      && rm /tmp/upx.tar.xz; \
    fi

# Ubuntu's z3 is too old for some of the proofs the tests ask for.
ARG Z3_VERSION=5.4.1
ARG Z3_SHA256=b548bac48ef2452b4e09ea2945cf4b011d5f43fcf39e4799df268ee7e0769d85
RUN curl --retry 5 -fsSLo /tmp/z3.zip "https://github.com/Z3Prover/z3/releases/download/z3-${Z3_VERSION}/z3-${Z3_VERSION}-x64-glibc-2.39.zip" \
 && printf '%s  /tmp/z3.zip\n' "${Z3_SHA256}" | sha256sum -c - \
 && unzip -q /tmp/z3.zip -d /opt \
 && ln -s "/opt/z3-${Z3_VERSION}-x64-glibc-2.39/bin/z3" /usr/local/bin/z3 \
 && rm /tmp/z3.zip

# Wine runs the Windows emulation fixtures natively, to compare with.
RUN if [ "$SIGNATURE_BUILD" != 1 ]; then \
      dpkg --add-architecture i386 \
      && apt-get update \
      && apt-get install -y --no-install-recommends wine wine64 wine32:i386 \
      && rm -rf /var/lib/apt/lists/*; \
    fi

# The tests run under nextest; the hardware checks run their programs for other
# architectures under the QEMU user emulators.
ARG NEXTEST_VERSION=0.9.154
ARG NEXTEST_SHA256=4168dffaa1d41dd9490c7027e4f59fe654d0a139cebcc96bf418d42c7c4b0e31
RUN curl --retry 5 -fsSLo /tmp/nextest.tar.gz "https://github.com/nextest-rs/nextest/releases/download/cargo-nextest-${NEXTEST_VERSION}/cargo-nextest-${NEXTEST_VERSION}-x86_64-unknown-linux-gnu.tar.gz" \
 && printf '%s  /tmp/nextest.tar.gz\n' "${NEXTEST_SHA256}" | sha256sum -c - \
 && tar -C /usr/local/bin -xzf /tmp/nextest.tar.gz cargo-nextest \
 && rm /tmp/nextest.tar.gz \
 && apt-get update \
 && apt-get install -y --no-install-recommends qemu-user \
 && rm -rf /var/lib/apt/lists/*

WORKDIR /work

CMD ["cargo", "test"]

FROM tests AS fixtures

# tests/scripts/make_fixtures.sh says which fixtures each clang builds: Ubuntu's 18, or 21 or
# 23 from apt.llvm.org.
RUN echo "deb [signed-by=/usr/share/keyrings/llvm.gpg] http://apt.llvm.org/noble/ llvm-toolchain-noble-21 main" \
      >> /etc/apt/sources.list.d/llvm.list \
 && apt-get update \
 && apt-get install -y --no-install-recommends \
      clang-18 lld-18 llvm-18 clang-21 lld-21 llvm-21 \
 && rm -rf /var/lib/apt/lists/*

# A newer Go builds one Go fixture.
ARG NEWER_GO=1.27.4
ARG NEWER_GO_SHA256=7226736c2339719cda28fbf3a54d71aa63bcefe376e98cef00034268dab24840
RUN curl --retry 5 -fsSLo /tmp/go.tar.gz "https://go.dev/dl/go${NEWER_GO}.linux-amd64.tar.gz" \
 && printf '%s  /tmp/go.tar.gz\n' "${NEWER_GO_SHA256}" | sha256sum -c - \
 && mkdir -p /opt/go-newer \
 && tar -C /opt/go-newer --strip-components=1 -xzf /tmp/go.tar.gz \
 && rm /tmp/go.tar.gz

# The Rust fixtures in tests/fixtures/ are built with an older Rust, whose
# standard library the tests name addresses and functions in.
ARG FIXTURE_RUST_VERSION=1.98.1
RUN rustup toolchain install "${FIXTURE_RUST_VERSION}" --profile minimal
