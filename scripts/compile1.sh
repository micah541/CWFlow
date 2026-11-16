#!/usr/bin/env bash
# Compile project files one at a time to .olean (as lake build would), stopping at the first error.
# usage: scripts/compile1.sh Foo/Bar.lean ...   (LINES_SHOWN=200 to see more of a failure)
# All the work is in ../tools/leanjob.py (shared by SLAG master, CWFlow, Whitney): one Lean at a time across
# the projects, a hard memory limit, no orphaned lean.exe, and it waits or stops instead of starving the
# machine. See the top of that file for the LEAN_* settings.
python "$(dirname "$0")/../../tools/leanjob.py" "$@"
exit $?
