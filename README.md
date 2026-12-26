# Reconstruction of Pure Gaussian States from Tiny Marginal Purities: Near-Minimal Experiments and Stability Barriers

**Lean supplement of 27 December 2026.** [Finite parity experiments and cycle tests](formal/2026-12-27/README.md) gives the exact assumptions, conclusions and replay instructions. The manuscript and its archived proof files are unchanged.

**Ali Reza Motavalli** · Independent researcher · [ORCID 0009-0002-7640-125X](https://orcid.org/0009-0002-7640-125X)

[Read the preprint (PDF)](TinySubsystems.pdf) · [LaTeX source](TinySubsystems.tex) · [Reproducibility archive](pure-gaussian-marginal-reconstruction-reproducibility.zip)

This unrefereed preprint studies reconstruction of centered, pure, labeled single-mode Gaussian covariances from scalar reduced purities on at most three parties, modulo local symplectic congruence and common time reversal.

- An exact global reconstruction implication handles arbitrary positive pure competitors. The supplied foundational proof and exact rank certificates distinguish generic uniqueness from local differential rank.
- A sharp combinatorial retained-row count, in the all-singleton/all-pair strategy, is attained on an infinite family of cyclic triple designs. Actual rank sufficiency for the neighboring balanced menu is certified at 17, 19 and 23 modes, not at every size.
- Compact regular reference sets admit a quantitative inverse and a parametric finite-shot recovery bound, while exceptional aliases preclude uniform consistency over the unseparated generic class.
- On a specific connected signed-cycle family of even length ℓ, known two-point discrimination requires order t^−(2ℓ−2) copies under one adaptive binary parity string per copy, but only order t^−ℓ shots under full joint local parity. For identical centered Gaussian copies, local SWAP signs have the same joint probability law as photon-number parity. This is not a minimax rate for arbitrary-state reconstruction.

The finite Cayley covariance construction, exact all-cut identity and selected algebraic, combinatorial and risk inequalities have Lean proofs. The precise verification boundary is in [VERIFICATION.md](VERIFICATION.md); foundational generic geometry and analytic/statistical steps are also documented as written arguments. The reproducibility archive contains relevant scientific supporting proofs, exact modular and rational test scripts and source-only replay instructions.

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

OpenAI ChatGPT assisted with mathematical development, formalization, computation and drafting. In the original study, Google Gemini assisted with mathematical critique and refinement.

**Citation and license:** [CITATION.cff](CITATION.cff), [CC BY 4.0](LICENSE). This preprint has not undergone external peer review.

## Revision of 26 December 2026

The [archive concordance](CONCORDANCE.md) records the internal provenance of R9–R11, including the R10 heading retained in the R11 directory. The sign argument cites [Urschel et al., Lemma 2](https://proceedings.mlr.press/v70/urschel17a/urschel17a.pdf#page=5) and the [two-copy signed ring](https://github.com/alirezmota-zo/gaussian-two-copy/blob/12d06eb872762be021c0678d3fd0d8b57c0269af/two_copy.tex#L347). The Cayley pair has a nonzero order-ℓ singleton contrast.

The theorem statements and Lean sources are unchanged. The accompanying receipts document the original checks. The editorial revision was prepared with OpenAI Codex.

---

[Voluntary gifts](https://alirezmota-zo.github.io/donate)
