# An explicit lower density bound for base-2 non-Wieferich primes

**Version 1 · 17 December 2026**  
[Six-page manuscript](Paper/WieferichV1.pdf) · [LaTeX source](Paper/main.tex) · [Readable source](Paper/WieferichRefined.md) · [Density claim in Mathlib](Review/Claim.lean)

David Martinez initiated the project and is the submitter. He directed the questions and requested attempts to disprove the results. He claims no mathematical authorship and reports that he does not understand the proof well enough to verify it. OpenAI's ChatGPT working through Codex developed the arguments beyond the cited work, adapted and wrote Lean code, ran checks and drafted the manuscript. This work awaits independent human review. Reports of errors or prior results are welcome.

## What does 16% mean?

For an odd prime p, divide 2^(p−1) − 1 by p. This always gives an integer. If that integer is divisible by p again, the prime is called Wieferich in base 2. For example, 2^6 − 1 is 63. Dividing by 7 gives 9, which is not divisible by 7. So 7 goes in the non-Wieferich count.

List every prime up to a cutoff and count how many odd primes fail that second divisibility test. The first result says that once the cutoff is sufficiently large, more than 16% of the entire list will fail it. The threshold is unspecified. The proportion might be much higher and need never approach 16%. No conclusion about each consecutive group of 100 primes follows.

An infinite list can still form a vanishing fraction of all primes. The bound rules that out for non-Wieferich primes. It remains consistent with every sufficiently large prime being non-Wieferich.

The second result assigns a matrix to each prime p ≥ 7. Its rank counts independent rows after reduction modulo p. For the same p, the two predicted values differ by twice the integer part of p/6. The smaller value characterizes the Wieferich case. This gives another way to recognize the property without showing that it occurs again.

## Statements

- **Discount.lean** proves `base_two_nonWieferich_refined`, a lower bound of approximately 0.16006265955 on the liminf of the fraction of all primes up to each natural cutoff that are odd and fail the base-2 Wieferich congruence. It explicitly states the modular test, the counting interval and the constant. The separate theorem `base_two_nonWieferich_sixteen` proves that this liminf is strictly above 4/25.
- **ExactRank.lean** proves `Blocks.exactRank` for every reduction of the full locally scaled rational matrix. `Blocks.exactRankWitness` gives existence. For primes p ≥ 7 the two possible ranks differ by twice the integer part of p/6. The smaller rank occurs exactly when p² divides 2^(p−1)−1.
- **Check.lean** preserves the original 0.1403847943… lower bound. **Converse.lean** preserves the earlier threshold characterization. The two stronger results have separate proofs that reuse the underlying estimates.

The density proof uses a rank upper bound for Wieferich primes. Its import chain does not require the exact non-Wieferich rank. The results imply neither a third Wieferich prime nor any positive lower bound for their number beyond the known examples.

## Reproduction

Use an empty directory for extraction. The Lean toolchain is pinned to 4.36.0, and the Mathlib revision and dependency graph are pinned in lakefile.toml and lake-manifest.json. The build recorded here used the installed toolchain and dependency cache with fresh project outputs. A clean installation of all dependencies has not been run on a different computer.

1. Check the files with `shasum -a 256 -c SHA256SUMS`.
2. On a new machine with a POSIX shell, git and curl, inspect and run `sh setup.sh`. This step requires network access. If elan is absent, setup downloads and runs its official installer with a project-local home.
3. Run `sh verify.sh`. Look for success from Lake and the final declarations' axiom reports. The direct Lean invocation after the build checks the updated source again. The only reported axioms for the main results are propext, Classical.choice and Quot.sound.
4. Run `sh Review/check.sh` after the build. The definitions in Review/Claim.lean import only Mathlib. Review/Match.lean requires the project theorems to have the indicated types. This is a direct Lean check of the two density assertions. A human reader must still evaluate whether the statements describe the intended mathematics.
5. Optionally run `sh replay.sh` after the build to check each project's compiled declarations one module at a time against the imported environment. It may take several minutes. This uses the same Lean kernel, without rebuilding all of Mathlib from primitives.
6. The separate numerical tests need Python 3.9 or later and a C++17 compiler. Run `sh Tests/run.sh`. It regenerates and compares the rank and entry checks, including tests deliberately using a missing or wrongly signed correction. The test data in Tests/ranks.txt have columns p, Fermat quotient mod p, dimension, observed rank and predicted rank. The large mismatch counts at 1091 and 3517 in full_blocks.log are expected negative controls. The test deliberately omits the Fermat quotient correction, which vanishes for 1093 and 3511.

## Guide for a reviewer

- Compare the rational matrix and interval definitions in Shift, Entries and FourBlocks with the paper. Check the pole witnesses in Reduction and the triangular argument in ExactRank.
- Compare the determinant loss in FiniteBound with the cost of restoring both rows and columns. Inspect the nonvanishing hypothesis in Anchor, then the growth bound in Size.
- For the stronger count, review weightedPrefix, transition and improvedAll in Discount. The key is that the weight of the last prefix is zero, so the proof can use strong induction. The parameter r is chosen for convenience and is not claimed to be optimal.
- See LICENSE and NOTICE for portions adapted from Henrik Bachmann. This record makes no priority claim. The Apache 2.0 license and attribution for the adapted code are preserved.

## Scope of verification

The PDF was built locally with Tectonic 0.17.0. Page 6 gives the SHA-256 digest of PROOF-SHA256SUMS. Check it with `shasum -a 256 PROOF-SHA256SUMS`, then run `shasum -a 256 -c PROOF-SHA256SUMS` to identify the exact proof inputs. The separate SHA256SUMS also covers the PDF, documentation and tests.

VerifiedBuild.log records the version 1 build. Review/Match.log records the check of the two density statements. OriginalReplay.log covers the 20 unchanged shared modules plus a historical module called Wieferich, absent from this release and outside both proof chains. DiscountReplay.log covers the added density module. All 21 proof sources match their previously replayed versions byte for byte. The replay uses the same Lean kernel and its imported environment. It does not check the prose or establish novelty.
