FROM ubuntu:26.04@sha256:a8417def3fc37c2d8cf513fe69ef871d415a45a27847779fae461c5047710edd
RUN apt-get update \
 && apt-get install -y --no-install-recommends cmake gcc g++ make libgmp-dev libuv1-dev libssl-dev pkgconf git cargo rustc python3 patchelf ca-certificates \
 && rm -rf /var/lib/apt/lists/*
ENV CC=gcc CXX=g++
