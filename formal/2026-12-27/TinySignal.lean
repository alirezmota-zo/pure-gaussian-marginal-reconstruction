import TinyParity
import CayleyRatio

/-!
From the exact signed-cycle determinant to a uniform testing estimate.
Companion to Ali Reza Motavalli, Reconstruction of Pure Gaussian States
from Tiny Marginal Purities. Formal development assisted by OpenAI Codex.
-/

noncomputable section
namespace TinySignal
open TinyGaussian TinyParity Finset Matrix Filter Topology

variable {n : ℕ}

def load (S : Finset (Fin n)) (t : ℝ) :=
  cycleLoaded (fun i => if i ∈ S then -1 else 1) t

def flipped (a : Fin n) (S : Finset (Fin n)) (t : ℝ) :=
  flipEdge (load S t) a (finRotate n a)

theorem continuous_load (S : Finset (Fin n)) : Continuous (load S) := by
  refine continuous_matrix fun i j => ?_
  simp only [load, cycleLoaded]
  split_ifs <;> fun_prop

theorem continuous_flipped (a : Fin n) (S : Finset (Fin n)) :
    Continuous (flipped a S) := by
  refine continuous_matrix fun i j => ?_
  simp only [flipped, flipEdge]
  split_ifs
  · exact ((continuous_load S).matrix_elem i j).neg
  · exact (continuous_load S).matrix_elem i j

theorem load_det_zero (S : Finset (Fin n)) :
    (load S 0).det = (-1 : ℝ) ^ S.card := by
  have h : load S 0 = diagonal (fun i => if i ∈ S then (-1 : ℝ) else 1) := by
    ext i j
    simp [load, cycleLoaded, Matrix.diagonal_apply]
  rw [h, det_diagonal, Fintype.prod_ite_mem, Finset.prod_const]

theorem load_contrast (hn : 3 ≤ n) (he : Even n) (a : Fin n) (S : Finset (Fin n)) (t : ℝ) :
    (flipped a S t).det - (load S t).det = 4 * t ^ n :=
  cycle_loaded_contrast hn he _ t a

theorem flipped_det_zero (hn : 3 ≤ n) (he : Even n) (a : Fin n) (S : Finset (Fin n)) :
    (flipped a S 0).det = (-1 : ℝ) ^ S.card := by
  have h := load_contrast hn he a S 0
  rw [zero_pow (show n ≠ 0 by omega), mul_zero, sub_eq_zero, load_det_zero] at h
  exact h

theorem load_sub (S : Finset (Fin n)) (t : ℝ) :
    load (∅ : Finset (Fin n)) t - (2 : ℝ) • diagonal (fun i => if i ∈ S then (1 : ℝ) else 0) =
      load S t := by
  simpa [load] using cycle_projector_sub S t

theorem flipped_sub (hn : 3 ≤ n) (a : Fin n) (S : Finset (Fin n)) (t : ℝ) :
    flipped a ∅ t - (2 : ℝ) • diagonal (fun i => if i ∈ S then (1 : ℝ) else 0) =
      flipped a S t := by
  unfold flipped
  rw [flip_sub_projector _ _ _ (Ne.symm (rotate_fixed_free (by omega) a)), load_sub]

theorem reciprocal (M L : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (hm : M.det ≠ 0) (hl : L.det ≠ 0)
    (hh : M - (2 : ℝ) • diagonal (fun i => if i ∈ S then (1 : ℝ) else 0) = L) :
    (principalCayley M S)⁻¹ = (-1 : ℝ)^S.card * M.det / L.det := by
  have h := cayley_actual_principal_det M S (isUnit_iff_ne_zero.mpr hm)
  rw [hh] at h
  change (-1 : ℝ)^S.card * principalCayley M S * M.det = L.det at h
  have hp : principalCayley M S ≠ 0 := by
    intro e
    rw [e, mul_zero, zero_mul] at h
    exact hl h.symm
  field_simp
  linarith

def coefficient (a : Fin n) (S : Finset (Fin n)) (t : ℝ) : ℝ :=
  4 * (-1 : ℝ)^S.card * ((load (∅ : Finset (Fin n)) t).det - (load S t).det) /
    ((load S t).det * (flipped a S t).det)

theorem coefficient_zero (hn : 3 ≤ n) (he : Even n) (a : Fin n) (S : Finset (Fin n)) :
    coefficient a S 0 = 4 * ((-1 : ℝ)^S.card - 1) := by
  have heq : (-1 : ℝ)^S.card * (-1 : ℝ)^S.card = 1 := by
    rw [← mul_pow]; norm_num
  rw [coefficient, flipped_det_zero hn he, load_det_zero, load_det_zero, heq,
    Finset.card_empty, pow_zero, div_one]
  nlinarith

theorem exact_signal (hn : 3 ≤ n) (he : Even n) (a : Fin n) (S : Finset (Fin n)) (t : ℝ)
    (hm : (load (∅ : Finset (Fin n)) t).det ≠ 0) (hn' : (flipped a ∅ t).det ≠ 0)
    (hb : (load S t).det ≠ 0) (ha : (flipped a S t).det ≠ 0) :
    (principalCayley (load (∅ : Finset (Fin n)) t) S)⁻¹ - (principalCayley (flipped a ∅ t) S)⁻¹ =
      t ^ n * coefficient a S t := by
  rw [reciprocal _ _ S hm hb (load_sub S t),
    reciprocal _ _ S hn' ha (flipped_sub hn a S t), coefficient]
  field_simp
  rw [show (flipped a ∅ t).det = 4 * t^n + (load (∅ : Finset (Fin n)) t).det from
    sub_eq_iff_eq_add.mp (load_contrast hn he a ∅ t),
    show (flipped a S t).det = 4 * t^n + (load S t).det from
    sub_eq_iff_eq_add.mp (load_contrast hn he a S t)]
  ring

#print axioms continuous_load
#print axioms continuous_flipped
#print axioms load_det_zero
#print axioms load_contrast
#print axioms flipped_det_zero
#print axioms load_sub
#print axioms flipped_sub
#print axioms reciprocal
#print axioms coefficient_zero
#print axioms exact_signal


theorem load_det_near (S : Finset (Fin n)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (load S t).det ≠ 0 :=
  (continuous_load S).matrix_det.continuousAt.eventually_ne (by
    rw [load_det_zero]; exact pow_ne_zero _ (by norm_num))

theorem flipped_det_near (hn : 3 ≤ n) (he : Even n) (a : Fin n) (S : Finset (Fin n)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (flipped a S t).det ≠ 0 :=
  (continuous_flipped a S).matrix_det.continuousAt.eventually_ne (by
    rw [flipped_det_zero hn he]; exact pow_ne_zero _ (by norm_num))

theorem coefficient_continuous (hn : 3 ≤ n) (he : Even n) (a : Fin n) (S : Finset (Fin n)) :
    ContinuousAt (coefficient a S) 0 := by
  have hb : (load S 0).det ≠ 0 := by rw [load_det_zero]; exact pow_ne_zero _ (by norm_num)
  have ha : (flipped a S 0).det ≠ 0 := by
    rw [flipped_det_zero hn he]; exact pow_ne_zero _ (by norm_num)
  exact (continuousAt_const.mul
    ((continuous_load (∅ : Finset (Fin n))).matrix_det.continuousAt.sub
      (continuous_load S).matrix_det.continuousAt)).div
        ((continuous_load S).matrix_det.continuousAt.mul
          (continuous_flipped a S).matrix_det.continuousAt) (mul_ne_zero hb ha)

/-- Uniform little-o remainder on the actual signed-cycle principal
determinants. The neighborhood is common to all subsets for fixed n. -/
theorem uniform_signal (hn : 3 ≤ n) (he : Even n) (a : Fin n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ S : Finset (Fin n),
      |(principalCayley (load (∅ : Finset (Fin n)) t) S)⁻¹ -
       (principalCayley (flipped a ∅ t) S)⁻¹ -
        4 * t ^ n * ((-1 : ℝ) ^ S.card - 1)| ≤ ε * t ^ n := by
  rw [Filter.eventually_all]
  intro S
  have ht := (coefficient_continuous hn he a S).tendsto
  rw [coefficient_zero hn he] at ht
  have hs := ht.eventually (Metric.ball_mem_nhds _ hε)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [load_det_near S, flipped_det_near hn he a S,
    load_det_near (∅ : Finset (Fin n)), flipped_det_near hn he a ∅, hs]
    with t hb ha hm hn' hd
  intro ht'
  have ht0 : 0 < t := ht'
  rw [Real.dist_eq] at hd
  rw [exact_signal hn he a S t hm hn' hb ha,
    show t^n * coefficient a S t - 4 * t^n * ((-1 : ℝ)^S.card - 1) =
    (coefficient a S t - 4 * ((-1 : ℝ)^S.card - 1)) * t^n by ring,
    abs_mul, abs_of_pos (pow_pos ht0 n)]
  exact mul_le_mul_of_nonneg_right hd.le (pow_nonneg ht0.le n)

#print axioms load_det_near
#print axioms flipped_det_near
#print axioms coefficient_continuous
#print axioms uniform_signal


/-- The physical measurement interface is equality of the sign moments
with the corresponding reciprocal principal determinants. -/
def Records (a : Fin n) (t : ℝ) (p q : (Fin n → Bool) → ℝ) : Prop :=
  (∀ S, moment p S = (principalCayley (load (∅ : Finset (Fin n)) t) S)⁻¹) ∧
  (∀ S, moment q S = (principalCayley (flipped a ∅ t) S)⁻¹)

/-- All-odd contrast and the necessary shot scale, with no hypothesis on
the individual all-odd probabilities and no Taylor remainder input. -/
theorem actual_lower (hn : 3 ≤ n) (he : Even n) (a : Fin n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p q : (Fin n → Bool) → ℝ,
      Law p → Law q → Records a t p q →
      |p (fun _ => false) - q (fun _ => false) - 4 * t^n| ≤ t^n ∧
      ∀ (N : ℕ) (test : (Fin N → Fin n → Bool) → ℝ), (∀ x, 0 ≤ test x ∧ test x ≤ 1) →
        rejectPlus p test ≤ 1/4 → acceptPlus q test ≤ 1/4 →
        1/2 ≤ (N : ℝ) * (2 ^ n * (9 * t^n)) := by
  let : Nonempty (Fin n) := ⟨a⟩
  filter_upwards [uniform_signal hn he a 1 (by norm_num), self_mem_nhdsWithin]
    with t h ht
  intro p q hp hq hr
  have hs (S : Finset (Fin n)) : |moment p S - moment q S -
      4 * t^n * ((-1 : ℝ)^S.card - 1)| ≤ t^n := by
    rw [hr.1, hr.2]
    simpa only [one_mul] using h S
  refine ⟨odd_contrast p q (4 * t^n) (t^n) hs, ?_⟩
  intro N test htst h₁ h₂
  have ht' : 0 < t := ht
  simpa only [Fintype.card_fin] using cycle_necessary p q (t^n) (pow_nonneg ht'.le n)
    hp hq hs test htst h₁ h₂

/-- A matching explicit test and two-sided Hellinger bounds, conditional
only on the minus all-odd upper estimate in addition to the measurement law. -/
theorem actual_upper (hn : 3 ≤ n) (he : Even n) (a : Fin n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p q : (Fin n → Bool) → ℝ,
      Law p → Law q → Records a t p q → q (fun _ => false) ≤ t^n / 8 →
      (t^n ≤ hellingerSq p q ∧ hellingerSq p q ≤ 2 ^ n * (9 * t^n)) ∧
      ∀ N : ℕ, 1 ≤ (N : ℝ) * t^n → (N : ℝ) * t^n ≤ 2 →
        rejectPlus p (eventTest (N := N) (fun _ => false)) ≤ 1/4 ∧
        acceptPlus q (eventTest (N := N) (fun _ => false)) ≤ 1/4 := by
  let : Nonempty (Fin n) := ⟨a⟩
  filter_upwards [uniform_signal hn he a 1 (by norm_num), self_mem_nhdsWithin]
    with t h ht
  intro p q hp hq hr hq0
  have ht' : 0 < t := ht
  have hu : 0 ≤ t^n := pow_nonneg ht'.le n
  have hs (S : Finset (Fin n)) : |moment p S - moment q S -
      4 * t^n * ((-1 : ℝ)^S.card - 1)| ≤ t^n := by
    rw [hr.1, hr.2]
    simpa only [one_mul] using h S
  constructor
  · simpa only [Fintype.card_fin] using
      cycle_hellinger p q (t^n) hu hp hq hs (by linarith)
  · intro N h₁ h₂
    exact cycle_sufficient p q (t^n) (t^n/8) hp hq hs hq0 h₁ (by linarith)

#print axioms actual_lower
#print axioms actual_upper

end TinySignal
