#!/usr/bin/env bash
# Compile and export the independent statement and the solution in separate environments.
set -euo pipefail
cd "$(dirname "$0")/.."
src="$PWD/comparator"
target=PalomarChallenge.independent_challenge
options=()
case "$*" in
  '') ;;
  --paranoid) options+=(--paranoid) ;;
  *) echo "usage: bash comparator/check.sh [--paranoid]" >&2; exit 2 ;;
esac

(cd "$src" && sha256sum -c Challenge.sha256)
mkdir -p .lake/comparator
out=$(mktemp -d "$PWD/.lake/comparator/run.XXXXXXXX")
echo "Check directory: $out"
mkdir "$out/tmp"
export TMPDIR="$out/tmp"
# Large exports live only for this run. Keep the small logs and object files.
trap 'rm -f -- "$out"/{Challenge,Weak,Nonempty,Solution}.ndjson' EXIT
lake build VCSimpler.Spectrum
prefix=$(lean --print-prefix)
tools=$prefix/bin

# Use the project's pinned, locally built dependencies. Only Mathlib and its
# dependencies are on the reference side. Bind real paths for shared caches.
base=(bwrap --ro-bind / / --tmpfs /home --tmpfs /root --tmpfs /tmp --tmpfs /run/user
  --dev /dev --proc /proc --clearenv --unshare-all --die-with-parent --new-session
  --ro-bind "$prefix" "$prefix" --setenv PATH "$tools:/usr/bin:/bin" --setenv HOME /tmp)
binds=()
search=
add_library() {
  local path
  path=$(realpath -e "$1/.lake/build/lib/lean")
  binds+=(--ro-bind "$path" "$path")
  search+="$path:"
}
add_library .lake/packages/mathlib
deps=$(jq -r '.packages[].name' .lake/packages/mathlib/lake-manifest.json)
for name in $deps; do
  if [[ -d ".lake/packages/$name/.lake/build/lib/lean" ]]; then
    add_library ".lake/packages/$name"
  fi
done

# Additional declarations requested by the pinned Lake Comparator exporter.
primitives=(propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow
  Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
  Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind)
compile_export() {
  local name=$1 file=$2 module=$3
  shift 3
  echo "Compiling and exporting $name"
  mkdir "$out/$name"
  local sandbox=("${base[@]}" "${binds[@]}" --bind "$out/$name" /home/output
    --ro-bind "$file" "/home/work/$module.lean" --chdir /home/work
    --setenv LEAN_PATH "/home/output:$search$prefix/lib/lean")
  "${sandbox[@]}" -- "$tools/lean" -R . -DautoImplicit=false -DrelaxedAutoImplicit=false \
    "$@" -o "/home/output/$module.olean" "$module.lean"
  "${sandbox[@]}" -- "$tools/leanexport" "$module" -- "$target" "${primitives[@]}" \
    > "$out/$name.ndjson"
}
compare() {
  local candidate=$1
  shift
  local config="$src/comparator.json"
  # In paranoid mode Lake registers Nanoda itself and rejects a duplicate name.
  if [[ ${1:-} == --paranoid ]]; then
    jq 'del(.external_kernels.nanoda)' "$config" > "$out/paranoid.json"
    config="$out/paranoid.json"
  fi
  COMPARATOR_BWRAP=/usr/bin/bwrap PATH="$tools:/usr/bin:/bin" \
    "$tools/lake" comparator "$@" --config "$config" \
    --challenge-from-export "$out/Challenge.ndjson" --solution-from-export "$out/$candidate.ndjson"
}
reject() {
  local status=0
  compare "$1" > "$out/$1.log" 2>&1 || status=$?
  if [[ $status != 1 ]] || ! grep -Fq "$2" "$out/$1.log"; then
    tail -30 "$out/$1.log" >&2
    echo "Unexpected result for $1 (exit $status), expected $2" >&2
    exit 1
  fi
  echo "Rejected $1 as expected ($2)"
}

compile_export Challenge "$src/Challenge.lean" Challenge
# The admitted reference itself is an invalid solution.
reject Challenge "Illegal axiom detected: 'sorryAx'"
add_library .lake/packages/TauCeti
add_library .
sed '/^theorem independent_challenge :/,$d' "$src/Solution.lean" > "$out/Weak.lean"
printf '%s\n' 'theorem independent_challenge : True := True.intro' \
  'end PalomarChallenge' >> "$out/Weak.lean"
compile_export Weak "$out/Weak.lean" Solution
reject Weak "Challenge and solution theorem statement do not match: '$target'"

# Keep the theorem text unchanged, but check only nonempty finite domains.
sed -e '/(c : Code R (Fin n))/s/(Fin n)/(Fin (n+1))/' \
    -e '/_root_\.not_finite/s/(Fin n)/(Fin (n+1))/' "$src/Solution.lean" > "$out/Nonempty.lean"
compile_export Nonempty "$out/Nonempty.lean" Solution
reject Nonempty "Const does not match between challenge and target 'PalomarChallenge.NoFiniteModels'"
rm -f -- "$out/Nonempty.ndjson" "$out/Weak.ndjson"

compile_export Solution "$src/Solution.lean" Solution -DwarningAsError=true
compare Solution "${options[@]}" 2>&1 | tee "$out/Solution.log"
kernels=("Lean default" nanoda)
if (( ${#options[@]} )); then kernels+=("Lean paranoid" lean4lean con-leche con-ron); fi
for kernel in "${kernels[@]}"; do
  grep -Fq "$kernel kernel accepts the solution" "$out/Solution.log"
done
grep -Fxq 'Your solution is okay!' "$out/Solution.log"
