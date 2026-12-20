FROM ubuntu:26.04@sha256:a8417def3fc37c2d8cf513fe69ef871d415a45a27847779fae461c5047710edd
# Packages come from a dated Ubuntu snapshot so the image's package set does not drift
# with the live archive (spec R18). The base image has no CA bundle, so apt reaches the
# snapshot over HTTPS with only the repository's ISRG Root X1, checked by hash first.
COPY isrg-root-x1.pem /usr/local/share/audit-toolchain/isrg-root-x1.pem
RUN echo "22b557a27055b33606b6559f37703928d3e4ad79f110b407d04986e1843543d1  /usr/local/share/audit-toolchain/isrg-root-x1.pem" | sha256sum -c - \
 && echo 'Acquire::https::CaInfo "/usr/local/share/audit-toolchain/isrg-root-x1.pem";' > /etc/apt/apt.conf.d/99snapshot-ca \
 && sed -i -E 's#^URIs: .*#URIs: https://snapshot.ubuntu.com/ubuntu/20261218T200000Z#' /etc/apt/sources.list.d/ubuntu.sources \
 && apt-get update \
 && apt-get install -y --no-install-recommends cmake gcc g++ make libgmp-dev libuv1-dev libssl-dev pkgconf git cargo rustc python3 patchelf ca-certificates \
 && rm -rf /var/lib/apt/lists/*
ENV CC=gcc CXX=g++
