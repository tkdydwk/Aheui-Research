#!/bin/bash
cd /home/claude/lean; for f in "$@"; do LEAN_PATH=. tc/bin/lean -o $f.olean $f.lean; done
