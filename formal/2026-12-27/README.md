# Finite parity experiments, cycle tests and R11 independence

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

For a compact parameter set under the listed regularity and inverse assumptions, the finite product experiment gives an explicit least-squares risk bound. For even cycles the signed determinant contrast has a uniform remainder. The lower testing bound uses the stated parity dictionary. The upper test and squared Hellinger estimates also use the bound tⁿ/8 on the all-odd cell under the minus law.

## Scope

The optical parity identity, the rare-cell input, the passage to a single proper algebraic exceptional locus and the six-mode geometric argument remain separate.

The files `TinyCycleClassification.lean`, `CayleyCycleDet.lean`, `CayleyFinCycle.lean`, `CayleyPrincipal.lean`, `CayleyActualPrincipal.lean`, `CayleyRatio.lean` reproduce the published dependencies byte for byte.

## From Jacobian certificates to the R11 independence hypothesis

Fix a finite list of chart coordinates and a real tuple $x$ algebraically independent over $\mathbb Q$. Represent each selected determinant reading by $f_i=N_i/D_i$, with rational-coefficient polynomials in the chart coordinates. One rational point with all $D_i$ nonzero and a nonsingular square minor of the formal Jacobian certifies that the $f_i(x)$ are algebraically independent over $\mathbb Q$. Each selected row family can use different columns and a different witness point.

The six modules below formalize this step from the [R11 reconstruction argument](https://github.com/alirezmota-zo/pure-gaussian-marginal-reconstruction/blob/d0ff01425e07007185694c210da2a86722d6e4a5/TinySubsystems.tex#L75-L90). Names refer to the namespace `TinyGeneric`.

* `ChartDerivations` reproduces four proofs from the author's [original reproducibility archive](https://github.com/alirezmota-zo/pure-gaussian-marginal-reconstruction/blob/d0ff01425e07007185694c210da2a86722d6e4a5/pure-gaussian-marginal-reconstruction-reproducibility.zip), in `prior/R11/proofs/Extension.lean`, using the derivation type from `Motion.lean`. It uses separate imports and a local namespace. The theorem `extend_deriv` extends prescribed values on independent coordinates to a rational field derivation of the reals.
* `ReadingIndependence` proves the evaluated polynomial chain rule. If a polynomial relation holds and the matrix of derivations on its arguments is nonsingular, the evaluated gradient vanishes. Induction on total degree makes every formal partial derivative zero. A constant relation must itself vanish.
* `ReadingJacobian` clears the quotient-rule row denominators. For selected coordinates $j$ the matrix entries before division are $D_i\partial_j N_i-N_i\partial_j D_i$. A nonzero polynomial value at a rational point stays nonzero at $x$. Applying this to the denominators and the cleared determinant yields `independent_of_jacobian`. There are also results for polynomial rows and for rows divided by the nonzero reading, as used for logarithmic derivatives.
* `ModularReadings` gives a second route to the same witness. For integer polynomials and an integer point reduced into a field, `modular_witness` assumes the reduced denominators are nonzero and the selected matrix with entries $(D_i\partial_j N_i-N_i\partial_j D_i)/(N_i D_i)$ has nonzero determinant. It lifts the cleared determinant and denominator values to characteristic zero. The formula uses field arithmetic only. A zero reduced numerator would give a zero row under Lean's total division convention and is incompatible with the nonsingular minor.
* `R11Readings` uses the definitions of cuts, singleton labels, dimension count, retained rows and `LowerBounds` from the archived `MatchingJets`, `Observable`, `Supply` and `Lower` modules. The theorem `rank_to_lower` takes the identification of kept determinant values with the rational readings at $x$ and the row witnesses in `RankTests`. It derives the R11 independence hypothesis for all singletons, a selected $d=n(n-2)$ kept rows and, for each distinct pair, a selected $d-4$ kept rows containing both labels or neither. The exact size condition is $d+3n=n^2+n$.
* `ChartMinors` writes the real chart in mode-major order. With $Z=X^{-1}$, its four quadrature blocks are $Z$, $ZC$, $CZ$ and $CZC+X$. For integer polynomial matrices $X,C$, the polynomial numerator matrix has the corresponding blocks $A$, $AC$, $CA$ and $CAC+(\det X)X$, where $A=\operatorname{adj} X$. Theorem `chart_value` identifies each cut determinant with the determinant of the restricted numerator matrix divided by $(\det X)^{2|s|}$. Both quadratures of each selected mode count. A singleton witness forces the evaluated $\det X$ to be nonzero at independent coordinates by `chart_nonsingular`. For a nonempty set of modes, `chart_lower` therefore needs only independent coordinates and `RankTests` on these explicit rows. It derives `LowerBounds` for the chart determinant readings, assigning zero to unmeasured cuts as in the archived `Criterion` module.

### Limits of this transfer

The rank witnesses remain inputs. The results do not check the implementation of the derivative formulas in the rank programs, verify specific numerical ranks or construct witnesses for all sizes. The chart identity holds for arbitrary integer polynomial matrices whenever the evaluated $X$ is invertible. Symmetric matrix entries can share coordinates. Positivity, purity and the coverage of all positive pure covariances by the chart remain separate questions. These six modules establish the algebraic-independence premise of the R11 comparison under the stated hypotheses. The triangle condition, the passage to a single proper algebraic exceptional locus and the six-mode geometric argument lie outside their scope. They give no conditioning margin.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build and its dependencies on `LEAN_PATH`. Each command must succeed. The eight parity and cycle modules contain 56 axiom queries, of which 47 are in TinyParity and TinySignal. The six R11 modules contain 30 more, including four for the archived derivation proofs. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in TinyCycleClassification CayleyCycleDet CayleyFinCycle CayleyPrincipal CayleyActualPrincipal CayleyRatio TinyParity TinySignal ChartDerivations ReadingIndependence ReadingJacobian ModularReadings R11Readings ChartMinors
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v TinySignal
leanchecker --fresh -v ChartMinors
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
