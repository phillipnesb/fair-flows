#!/usr/bin/env bash
# Build the pages in docs/ from their Markdown sources with pandoc and XeLaTeX:
#   HANDBOOK.html, HANDBOOK.pdf, Fair-Flows-primer.pdf, Covenant-Relay.pdf
# Needs pandoc, xelatex and the fonts Latin Modern Roman and DejaVu Sans Mono.
# A PDF with a missing character stops the script, and the files in docs/ change only if all are built.
set -euo pipefail
cd "$(dirname "$0")/../docs"
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
# Characters that Latin Modern Roman lacks are taken from its mathematics font.
cat > "$out/header.tex" <<'TEX'
\usepackage{newunicodechar}
\newunicodechar{∸}{\ensuremath{\mathbin{\dot{-}}}}
\newunicodechar{≤}{\ensuremath{\le}}
\newunicodechar{≥}{\ensuremath{\ge}}
\newunicodechar{≠}{\ensuremath{\ne}}
\newunicodechar{⌊}{\ensuremath{\lfloor}}
\newunicodechar{⌋}{\ensuremath{\rfloor}}
\newunicodechar{Σ}{\ensuremath{\Sigma}}
\newunicodechar{ℕ}{\ensuremath{\mathbb{N}}}
\newunicodechar{→}{\ensuremath{\to}}
% Long Lean names may break after an underscore.
\renewcommand{\_}{\textunderscore\allowbreak}
\tracinglostchars=3
TEX
pdf() {  # pdf <name> [more pandoc options]
  local name=$1; shift
  pandoc "$name.md" -o "$out/$name.pdf" --pdf-engine=xelatex -H "$out/header.tex" -V papersize=a4 \
    -V geometry:margin=2.3cm -V mainfont="Latin Modern Roman" -V monofont="DejaVu Sans Mono" \
    -V monofontoptions=Scale=0.82 -V colorlinks=true "$@"
  echo "== docs/$name.pdf ($(pdfinfo "$out/$name.pdf" 2>/dev/null | awk '/Pages/ {print $2}') pages)"
}
pandoc HANDBOOK.md -o "$out/HANDBOOK.html" --standalone --mathml
pdf HANDBOOK
# These two carry their title as the first heading.
pdf Fair-Flows-primer --shift-heading-level-by=-1
pdf Covenant-Relay --shift-heading-level-by=-1
cp "$out"/*.html "$out"/*.pdf .
