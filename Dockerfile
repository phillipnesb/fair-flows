# A container with the tools of `python3 verify.py --tier full`: Lean (the version named in
# lean-toolchain, fetched by elan), gcc, Python with its packages, Node.js and XeLaTeX.
#   docker build -t cosmic-covenant .
#   docker run --rm cosmic-covenant                             # python3 verify.py --tier full
#   docker build --build-arg WITH_CBMC=1 -t cosmic-covenant .   # with CBMC 6.11.0 too
# The steps lean4checker and other-checkers are skipped in it: their tools are not installed.
FROM ubuntu:24.04
ARG WITH_CBMC=0
ENV DEBIAN_FRONTEND=noninteractive LANG=C.UTF-8
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl git bash gcc libc6-dev nodejs pandoc \
      python3 python3-numpy python3-cryptography python3-matplotlib \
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
# Fetches the toolchain, so that a run needs no network. verify.py builds again, in its own copy.
RUN lake build
CMD ["python3", "verify.py", "--tier", "full"]
