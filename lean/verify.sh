#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" != "--lake-env" ]]; then
  exec lake env bash "$0" --lake-env
fi
mkdir -p .lean-verified/BHWitness .lean-verified/Suite
export LEAN_PATH="$PWD/.lean-verified${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r path; do
  [[ "$path" =~ ^((BHWitness|Suite)/[A-Za-z0-9_]+|(BHWitness|Suite))\.lean$ ]]
  printf '\nChecking %s\n' "$path"
  lean -s 65536 -j 1 -o ".lean-verified/${path%.lean}.olean" "$path"
done < modules.txt
