#!/bin/bash
# usage: mkws.sh <package dir> <ws dir>
# Assembles the two gate workspaces (x86+common, rvv+hvx) from the package plus the gate/ tool snapshots.
set -e
PKG=$(readlink -f "$1"); WS=$(readlink -f "$2"); G="$PKG/gate"
rm -rf "$WS"; mkdir -p "$WS/x86ws/lib" "$WS/rvvws/lib"
cp -a "$PKG/x86" "$PKG/common" "$WS/x86ws/lib/"
cp -a "$G/x86-tools" "$WS/x86ws/tools"; cp "$G/x86-inventory.json" "$WS/x86ws/inventory.json"
cp -a "$PKG/rvv" "$PKG/hvx" "$WS/rvvws/lib/"
cp "$G/rvv-check.py" "$WS/rvvws/lib/check.py"
cp -a "$G/rvv-tools" "$WS/rvvws/tools"; cp "$G/rvv-inventory.json" "$WS/rvvws/inventory.json"
find "$WS" -name __pycache__ -prune -exec rm -rf {} \; 2>/dev/null || true
echo "ws ready: $WS"
