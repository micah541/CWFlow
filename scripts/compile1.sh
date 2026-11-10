#!/usr/bin/env bash
# Compile project files one at a time to .olean (as lake build would), stopping at the first error.
# usage: scripts/compile1.sh ShortTime/Linear/Foo.lean ...   (LINES_SHOWN=200 to see more of a failure)
# A directory lock (.lake/compile.lock) makes concurrent callers wait, so only one Lean process runs
# at a time (16 GB machine). A lock older than 30 minutes is treated as stale and removed.
# Shared with ../SLAG master so only one Lean process runs across both projects.
lock="../SLAG master/.lake/compile.lock"
while ! mkdir "$lock" 2>/dev/null; do
  if [ -n "$(find "$lock" -maxdepth 0 -mmin +30 2>/dev/null)" ]; then rmdir "$lock" 2>/dev/null; continue; fi
  sleep 10
done
trap 'rmdir "$lock" 2>/dev/null' EXIT
for f in "$@"; do
  m=${f%.lean}
  mkdir -p ".lake/build/lib/lean/$(dirname "$m")"
  start=$(date +%s)
  out=$(LEAN_NUM_THREADS=2 lake env lean -o ".lake/build/lib/lean/$m.olean" -i ".lake/build/lib/lean/$m.ilean" "$f" 2>&1)
  code=$?
  echo "== $f: exit $code ($(( $(date +%s) - start ))s)"
  echo "$out" | grep -E "error|declaration uses 'sorry'|declaration uses \`sorry\`" | head -20
  if [ $code -ne 0 ]; then echo "$out" | grep -v "^warning" | head -${LINES_SHOWN:-40}; exit 1; fi
done
exit 0
