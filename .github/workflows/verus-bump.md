---
description: Monthly bump of the pinned Verus version, repairing any proof breakage it causes.

"on":
  schedule:
    - cron: "0 6 15 * *"
  workflow_dispatch:
    inputs:
      target_date:
        description: "Release date to bump to (YYYY-MM-DD). Defaults to the newest."
        required: false
        type: string

permissions:
  contents: read
  pull-requests: read
  copilot-requests: write

network:
  allowed:
    - defaults
    - rust
    - github

tools:
  edit:
  bash:
    - ":*"

safe-outputs:
  report-failure-as-issue: false
  create-pull-request:
    title-prefix: "[verus-bump] "
    labels: [dependencies, verus, automated]
    draft: true
    if-no-changes: "ignore"

timeout-minutes: 60
max-turns: 40

if: ${{ needs.bump_and_verify.outputs.updated == 'true' && needs.bump_and_verify.outputs.verified != 'true' }}

jobs:
  bump_and_verify:
    name: Bump Verus and verify
    runs-on: ubuntu-latest
    outputs:
      updated: ${{ steps.bump.outputs.updated }}
      verified: ${{ steps.verify.outputs.verified }}
      release_date: ${{ steps.bump.outputs.release_date }}
      verus_version: ${{ steps.bump.outputs.verus_version }}
    steps:
      - name: Checkout repository
        uses: actions/checkout@v7
        with:
          submodules: recursive
      - name: Apply the version bump
        id: bump
        env:
          GH_TOKEN: ${{ github.token }}
          TARGET_DATE: ${{ inputs.target_date }}
        run: |
          set -uo pipefail
          args=()
          if [ -n "${TARGET_DATE:-}" ]; then
            args+=(--to "$TARGET_DATE")
          fi
          status=0
          ./tools/bump_verus.sh "${args[@]}" || status=$?
          case "$status" in
            0)
              version=$(sed -n 's/^VERUS_VERSION=//p' tools/install_verus | head -1)
              echo "updated=true" >> "$GITHUB_OUTPUT"
              echo "release_date=$(echo "$version" | cut -d. -f2-4 | tr '.' '-')" >> "$GITHUB_OUTPUT"
              echo "verus_version=$version" >> "$GITHUB_OUTPUT"
              ;;
            3)
              echo "updated=false" >> "$GITHUB_OUTPUT"
              ;;
            *)
              exit "$status"
              ;;
          esac
      - name: Install the new Verus toolchain
        if: steps.bump.outputs.updated == 'true'
        working-directory: tools
        run: ./install_verus --use-prebuilt
      - name: Verify at the new version
        id: verify
        if: steps.bump.outputs.updated == 'true'
        working-directory: source
        run: |
          set -o pipefail
          if cargo verus focus --release -- --multiple-errors=20 --trace --time 2>&1 | tee "$RUNNER_TEMP/verus-bump-verification.log"; then
            echo "verified=true" >> "$GITHUB_OUTPUT"
          else
            echo "verified=false" >> "$GITHUB_OUTPUT"
          fi
      - name: Save verification log
        if: steps.bump.outputs.updated == 'true'
        uses: actions/upload-artifact@v7
        with:
          name: verus-bump-verification
          path: ${{ runner.temp }}/verus-bump-verification.log
          if-no-files-found: error

  open_pr:
    name: Open the version bump pull request
    needs: [bump_and_verify]
    runs-on: ubuntu-latest
    permissions:
      contents: write
      pull-requests: write
    steps:
      - name: Checkout repository
        if: needs.bump_and_verify.outputs.verified == 'true'
        uses: actions/checkout@v7
        with:
          submodules: recursive
      - name: Apply the version bump
        if: needs.bump_and_verify.outputs.verified == 'true'
        env:
          GH_TOKEN: ${{ github.token }}
          TARGET_DATE: ${{ needs.bump_and_verify.outputs.release_date }}
        run: ./tools/bump_verus.sh --to "$TARGET_DATE"
      - name: Open the pull request
        if: needs.bump_and_verify.outputs.verified == 'true'
        env:
          GH_TOKEN: ${{ github.token }}
          RELEASE_DATE: ${{ needs.bump_and_verify.outputs.release_date }}
          VERUS_VERSION: ${{ needs.bump_and_verify.outputs.verus_version }}
          BASE_BRANCH: ${{ github.ref_name }}
        run: |
          set -euo pipefail
          branch="verus-bump/$RELEASE_DATE"
          git config user.name "github-actions[bot]"
          git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
          git switch -c "$branch"
          git commit -am "Update Verus to the $RELEASE_DATE release"
          git push --force "https://x-access-token:${GH_TOKEN}@${GH_HOST}/${GITHUB_REPOSITORY}.git" "HEAD:refs/heads/$branch"
          if [ -z "$(gh pr list --head "$branch" --state open --json number -q '.[].number')" ]; then
            body=$(printf '%s\n\n%s\n' \
              "Bumps the pinned Verus version to \`$VERUS_VERSION\` ($RELEASE_DATE release)." \
              "\`cargo verus focus --release\` reported no verification errors at the new version, so no proof repair was needed and no agent ran.")
            gh pr create --draft --base "$BASE_BRANCH" --head "$branch" \
              --title "[verus-bump] Update Verus to the $RELEASE_DATE release" --body "$body"
            gh pr edit "$branch" --add-label dependencies,verus,automated || true
          fi

steps:
  - name: Download the failed verification log
    uses: actions/download-artifact@v8
    with:
      name: verus-bump-verification
      path: /tmp/gh-aw/verification

  - name: Apply the version bump
    env:
      GH_TOKEN: ${{ github.token }}
      TARGET_DATE: ${{ needs.bump_and_verify.outputs.release_date }}
    run: ./tools/bump_verus.sh --to "$TARGET_DATE"

  - name: Install the new Verus toolchain
    working-directory: tools
    run: ./install_verus --use-prebuilt
---

# Monthly Verus Bump

The version pins have **already been updated for you** by the previous step.
`git diff` shows exactly what changed in `source/Cargo.toml` and
`tools/install_verus`, and the latest Verus toolchain is already installed.

Verification has already been run at the new version and it failed — that is
why you are here. Your job is to make the repository verify again, and to
explain what you did. The complete output from that run is available at
`/tmp/gh-aw/verification/verus-bump-verification.log`.

## What to do

1. Run `git --no-pager diff` to see which versions changed.
2. Read the saved verification log and reproduce its failure by running the
   exact workspace verification command below from `source/`.
3. Repair each failure. Focused package, module, or function checks are useful
   during iteration, but do not replace the full workspace check.
4. Run `./tools/fmt.sh` from the repository root and include any reformatting
   in your changes. Investigate formatter failures instead of ignoring them.
5. After your last change, including formatting, rerun the exact workspace
   command below and record its full output and exit status.

## Required verification scope

From the repository root, run:

```bash
cd source
cargo verus focus --release -- --multiple-errors=20 --trace --time
```

Do not substitute `cargo verus build` or run only from `source/verismo_main`.
That omits sibling workspace members such as `bitflags_verus/tests`, where
the original failure may occur. Do not exclude packages, change workspace
membership, or disable verification to obtain a passing result.

Compiler and Verus compatibility errors, including unverified trait impl
diagnostics, are failures too; do not dismiss them because other crates
report `0 errors`. Preserve the command's exit status when saving output
through a pipeline (`set -o pipefail`), and inspect the complete log rather
than only its final lines.

## Error in verus tool
Sometimes the latest verus and vstd does not match. You may encounter some unexpected 
verus error due to that. Try to use a older verus lib or verus tool version to solve it.

## How to repair a broken proof

A Verus upgrade may break the existing proofs due to different reasons, for example:
1. need extra proof for z3 solver: the statement is still true but the proof misses some facts (e.g., asserts, lemmas or triggers) explicitly;
2. vstd API changes.
3. wrong spec: very low likely.

Prioritize to fix proofs by considering case 1 and 2. Only try case 3 to fix
proof by modifying the spec statement if you can figure out a counterexample.

## Rules you must not break

This is a formal verification project. A proof that passes because it was
weakened is far worse than a proof that visibly fails.

You must **never**:

- introduce `assume(...)`;
- add `#[verifier::external_body]`, `#[verifier::external]`, or
  `#[verifier::exec_allows_no_decreases_clause]`;
- delete or weaken any `ensures`, `requires`, `invariant`, or `decreases`
  clause;
- change a specification so it matches whatever the solver happens to prove;
- comment out, `#[ignore]`, or delete a proof to make verification pass.

Only add proof steps that help the solver establish the **existing**
specification.

The one exception is case 3 above. You may change a specification **only** if
you can state a concrete counterexample showing the existing specification is
actually wrong. If you do, you must give that counterexample in the pull
request under a heading **"Specification changed"**, along with the old and new
statements. A specification change without a counterexample is never
acceptable — if you merely suspect a specification is wrong, leave the proof
failing and say so instead.

If you cannot repair a failure within these rules, **leave it failing** and
document the blocker and your attempted repairs in the pull request. This is
an incomplete repair, not a successful verification. Do not stop merely
because a narrower command passes or a failure appears unrelated to proofs.

## Opening the pull request

Open a pull request whether or not verification passes. It is created as a
draft either way.

Title: `Update Verus to the <release date> release`

The body must contain:

- the old and new versions, for both the crates.io pins and `VERUS_VERSION`;
- any notable upstream change that explains breakage — check the Verus commit
  log between the two revisions for toolchain or Z3 upgrades, which you can
  read with
  `curl -sS https://api.github.com/repos/verus-lang/verus/compare/<old-rev>...<new-rev>`
  (or the GitHub tools available to you);
- for each proof you repaired: which proof, why it broke, and what you added;
- the final workspace verification command, working directory, exit status,
  and result, plus the formatter result;
- a **"Specification changed"** section if you changed any specification, with
  the counterexample that justified it;
- a clearly marked **"Still failing"** section listing anything unresolved,
  with the error output. Omit this section only if verification is clean.

Do not describe a run as passing unless the exact full workspace command
above exited successfully after the last change, with no verification errors.
Per-crate `0 errors` messages do not establish workspace success when a later
crate, compiler, linker, or formatter fails.
