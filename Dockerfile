# Reproducible verification environment for the Cosmic Covenant bundle.
#   docker build -t cosmic-covenant .                    # standard tools (Lean, C, Python, XeLaTeX)
#   docker run --rm cosmic-covenant                      # python3 verify.py --tier full
#   docker build --build-arg WITH_CBMC=1 -t cosmic-covenant .   # also CBMC (adds ~6 min to a run)
# The Lean toolchain is pinned by lean-toolchain (leanprover/lean4:v4.14.0) and fetched by elan.
FROM ubuntu:24.04
ARG WITH_CBMC=0
ENV DEBIAN_FRONTEND=noninteractive LANG=C.UTF-8
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl git bash gcc libc6-dev python3 python3-numpy python3-cryptography pandoc \
      texlive-xetex texlive-latex-extra texlive-pictures texlive-fonts-recommended lmodern \
      fonts-lmodern fonts-dejavu-core poppler-utils \
    && rm -rf /var/lib/apt/lists/*
RUN if [ "$WITH_CBMC" = "1" ]; then \
      curl -sSfL -o /tmp/cbmc.deb \
        https://github.com/diffblue/cbmc/releases/download/cbmc-6.11.0/ubuntu-24.04-cbmc-6.11.0-Linux.deb \
      && apt-get update && apt-get install -y /tmp/cbmc.deb && rm -rf /var/lib/apt/lists/* /tmp/cbmc.deb; fi
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH
WORKDIR /bundle
COPY . .
# Fetch the pinned toolchain and warm the build cache at image build time.
RUN lake build
CMD ["python3", "verify.py", "--tier", "full"]
