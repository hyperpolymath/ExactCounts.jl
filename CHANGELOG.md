<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->
# Changelog

All notable changes to ExactCounts.jl are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow
semantic versioning once a version is tagged.

## [Unreleased]

### Added

- This changelog, reconstructed from the repository history and README. No
  feature is claimed here that is not in the code or the commit history.

### Changed

- `Project.toml` now carries a `description` and `license = "MPL-2.0"`, and
  `[compat]` bounds for the test extras (`Random`, `Test`, `TOML`) as well as
  for `SHA` and `julia`. Metadata only: no API change, so the version stays
  at 0.1.0 rather than taking a minor bump.

## [0.1.0] - untagged

The current `Project.toml` version. No git tag or GitHub release exists yet,
and the package is not in the General registry (see the README install
section).

### Added

- Exact integer counts, exact rational proportions and per-sample/per-group
  summaries for count tables, with display rounding marked as a rendering
  and lossy conversions refused or made explicit (`checked_count_sum`,
  storage/JSON forms that keep integers beyond 2^53 and rationals exact).
- Agda proofs (`--safe --without-K`) under `proofs/`: the overflow guard is
  exact, a sample's proportions sum to exactly 1 with refusals in the
  documented order, and the decimal rendering satisfies its rounding
  specification. `proofs/PROOF-STATUS.md` maps each theorem to the function
  and test that bind it and lists what is not proved.
- CI running the Agda proof gate and `Pkg.test()` on Julia 1.10 (the
  `[compat]` floor) and the current Julia release.
- Method-conditions and numeric-contracts documentation under `docs/`,
  stating what is claimed and what is not: the package describes and does
  not test, and produces no p-values, intervals or comparisons.
