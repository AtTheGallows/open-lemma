#!/bin/sh
# Copies the shared kit, engine, KaTeX and data next to each prototype so a folder can be served or published on its own.
S=/home/claude/platform/site; cd "$(dirname "$0")"
for d in a b c; do [ -d $d ] || continue; mkdir -p $d/assets $d/data; cp -r $S/dist-preview/assets/katex $d/assets/; cp $S/src/shared.js $S/src/graph.js $d/assets/; cp -r $S/dist-preview/data/catalog.json $S/dist-preview/data/chunks $d/data/; cp kit.js kit.css $d/
  { printf '<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">'; cat $d/index.html; } > $d/t.html; done
