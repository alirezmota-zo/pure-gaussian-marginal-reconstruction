# Finite parity experiments and cycle tests

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

For a compact parameter set under the listed regularity and inverse assumptions, the finite product experiment gives an explicit least-squares risk bound. For even cycles the signed determinant contrast has a uniform remainder. The lower testing bound uses the stated parity dictionary. The upper test and squared Hellinger estimates also use the bound tⁿ/8 on the all-odd cell under the minus law.

## Scope

Identification of the optical parity law with the reciprocal principal determinants, the rare-cell input, genericity and the six-mode geometric argument are separate.

The files `TinyCycleClassification.lean`, `CayleyCycleDet.lean`, `CayleyFinCycle.lean`, `CayleyPrincipal.lean`, `CayleyActualPrincipal.lean`, `CayleyRatio.lean` reproduce the published dependencies byte for byte.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 47 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in TinyCycleClassification CayleyCycleDet CayleyFinCycle CayleyPrincipal CayleyActualPrincipal CayleyRatio TinyParity TinySignal
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v TinySignal
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
