#!/bin/bash
# usage: mk_sums.sh <package dir> : regenerate <package dir>/SHA256SUMS (every file except SHA256SUMS itself; same method as the published v1.6.6 file)
cd "$1" || exit 2
find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS
wc -l SHA256SUMS
