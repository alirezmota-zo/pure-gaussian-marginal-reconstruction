import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Smooth.Field

/-!
# R11 derivations on independent chart coordinates

The four proofs below and the definitions of Diff and Jets are from
Ali Reza Motavalli, Tiny Subsystems, original reproducibility archive
at d0ff01425e07007185694c210da2a86722d6e4a5, prior/R11/proofs/Motion.lean
and Extension.lean. The namespace and imports are local to this supplement.
Adaptation assisted by Astra (OpenAI Codex).
-/
set_option autoImplicit false
noncomputable section
namespace TinyGeneric

abbrev Diff := Derivation ℚ ℝ ℝ
open scoped IntermediateField.algebraAdjoinAdjoin
open TrivSqZeroExt MvPolynomial

lemma smooth_subfield (K : IntermediateField ℚ ℝ) : Algebra.FormallySmooth K ℝ := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K ℝ
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

lemma smooth_adjoin {σ : Type} (v : σ → ℝ) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range v)) ℝ := by
  have : Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range v))
      (IntermediateField.adjoin ℚ (Set.range v)) :=
    .of_isLocalization (nonZeroDivisors _)
  have := smooth_subfield (IntermediateField.adjoin ℚ (Set.range v))
  exact .comp _ (IntermediateField.adjoin ℚ (Set.range v)) _

abbrev Jets := TrivSqZeroExt ℝ ℝ

lemma deriv_of_jet (f : ℝ →+* Jets) (hf : ∀ x, (f x).fst = x) :
    ∃ d : Diff, ∀ x, d x = (f x).snd := by
  let g : ℝ →+ ℝ := {
    toFun := fun x => (f x).snd
    map_zero' := by simp
    map_add' := by intro x y; simp }
  let l : ℝ →ₗ[ℚ] ℝ := g.toRatLinearMap
  have h : ∀ x y, l (x*y) = x • l y + y • l x := by
    intro x y
    change (f (x*y)).snd = x • (f y).snd + y • (f x).snd
    rw [map_mul,snd_mul,hf,hf,op_smul_eq_smul]
  exact ⟨Derivation.mk' l h,fun x => rfl⟩

set_option backward.isDefEq.respectTransparency false in
lemma extend_deriv {σ : Type} {v : σ → ℝ} (hv : AlgebraicIndependent ℚ v) (w : σ → ℝ) :
    ∃ d : Diff, ∀ i, d (v i) = w i := by
  let P := Algebra.adjoin ℚ (Set.range v)
  let jets : σ → Jets := fun i => ⟨v i,w i⟩
  let θ : P →ₐ[ℚ] Jets := (aeval jets).comp hv.aevalEquiv.symm.toAlgHom
  have h : (fstHom ℚ ℝ ℝ).comp (aeval jets) = aeval v := by
    ext i
    simp [jets]
  have ht (p : P) : (θ p).fst = algebraMap P ℝ p := by
    obtain ⟨u,rfl⟩ := hv.aevalEquiv.surjective p
    change ((aeval jets) (hv.aevalEquiv.symm (hv.aevalEquiv u))).fst = (aeval v) u
    rw [hv.aevalEquiv.symm_apply_apply]
    exact AlgHom.congr_fun h u
  let : Algebra P Jets := θ.toRingHom.toAlgebra
  let π : Jets →ₐ[P] ℝ := {
    (fstHom ℝ ℝ ℝ).toRingHom with
    commutes' := ht }
  have hs : Function.Surjective π := fst_surjective
  have hn : IsNilpotent (RingHom.ker π) := ⟨2,kerIdeal_sq ℝ ℝ⟩
  have : Algebra.FormallySmooth P ℝ := smooth_adjoin v
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id P ℝ) π hs hn
  have hg (x : ℝ) : (g x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id P ℝ) π hs hn x
  obtain ⟨d,hd⟩ := deriv_of_jet g.toRingHom hg
  refine ⟨d,fun i => ?_⟩
  have hgi : g (v i) = jets i := by
    have b : algebraMap P ℝ (hv.aevalEquiv (X i)) = v i := aeval_X _ _
    rw [←b,g.commutes]
    change (aeval jets) (hv.aevalEquiv.symm (hv.aevalEquiv (X i))) = jets i
    rw [hv.aevalEquiv.symm_apply_apply,aeval_X]
  rw [hd]
  change (g (v i)).snd = _
  rw [hgi]
  rfl

#print axioms extend_deriv
#print axioms smooth_subfield
#print axioms smooth_adjoin
#print axioms deriv_of_jet
end TinyGeneric
end
