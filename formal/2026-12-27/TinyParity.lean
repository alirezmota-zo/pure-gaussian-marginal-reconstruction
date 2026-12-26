import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Acquisition bounds for the regular inverse in Ali Reza Motavalli,
Reconstruction of Pure Gaussian States from Tiny Marginal Purities.
Formal development assisted by OpenAI Codex.
-/
noncomputable section
namespace TinyParity
open Finset

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {N : ℕ}

structure Law (w : Ω → ℝ) : Prop where
  nonneg : ∀ o, 0 ≤ w o
  mass : ∑ o, w o = 1

/-- Independent parity shots satisfy these single and pair moment identities.
Cross-cut independence is unnecessary. -/
structure Shots (w : Ω → ℝ) (Y : Fin N → Ω → ℝ) (p : ℝ) : Prop where
  sign : ∀ i o, (Y i o) ^ 2 = 1
  mean : ∀ i, ∑ o, w o * Y i o = p
  pair : ∀ i j, i ≠ j → ∑ o, w o * (Y i o * Y j o) = p ^ 2

def empirical (Y : Fin N → Ω → ℝ) (o : Ω) : ℝ := (∑ i, Y i o) / N

theorem centered (w : Ω → ℝ) (Y : Fin N → Ω → ℝ) (p : ℝ) (hw : Law w)
    (hy : Shots w Y p) (i j : Fin N) :
    (∑ o, w o * ((Y i o - p) * (Y j o - p))) =
      if i = j then 1 - p ^ 2 else 0 := by
  have h (o : Ω) : w o * ((Y i o - p) * (Y j o - p)) =
      w o * (Y i o * Y j o) - p * (w o * Y i o) - p * (w o * Y j o) + p ^ 2 * w o := by
    ring
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, hy.mean, hy.mean, hw.mass]
  by_cases he : i = j
  · subst j
    simp_rw [← sq, hy.sign]
    simp [hw.mass]
  · rw [hy.pair i j he, ite_eq_right he]
    ring

theorem empirical_variance (w : Ω → ℝ) (Y : Fin N → Ω → ℝ) (p : ℝ) (hw : Law w)
    (hy : Shots w Y p) (hn : 0 < N) :
    ∑ o, w o * (empirical Y o - p) ^ 2 = (1 - p ^ 2) / N := by
  have hn' : (N : ℝ) ≠ 0 := by positivity
  have h (o : Ω) : w o * (empirical Y o - p) ^ 2 =
      (∑ i, ∑ j, w o * ((Y i o - p) * (Y j o - p))) / (N : ℝ) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold empirical
    field_simp
  simp_rw [h, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  have hh (i : Fin N) : (∑ o, ∑ j, w o * ((Y i o - p) * (Y j o - p))) = 1 - p ^ 2 := by
    rw [Finset.sum_comm]
    simp [centered w Y p hw hy]
  simp_rw [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

def clip (a x : ℝ) : ℝ := max a (min 1 x)

theorem clip_error {a p : ℝ} (ha : a ≤ p) (hp : p ≤ 1) (x : ℝ) :
    |clip a x - p| ≤ |x - p| := by
  unfold clip
  rcases le_total x a with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h), abs_of_nonpos (sub_nonpos.mpr ha),
      abs_of_nonpos (sub_nonpos.mpr (h.trans ha))]
    linarith
  · rw [max_eq_right (le_min (ha.trans hp) h)]
    rcases le_total x 1 with hj|hj
    · rw [min_eq_right hj]
    · rw [min_eq_left hj, abs_of_nonneg (sub_nonneg.mpr hp),
        abs_of_nonneg (sub_nonneg.mpr (hp.trans hj))]
      linarith

theorem inverse_square {B x y : ℝ} (hb : 0 < B) (hx : (B ^ 3)⁻¹ ≤ x)
    (hy : (B ^ 3)⁻¹ ≤ y) :
    |x⁻¹ ^ 2 - y⁻¹ ^ 2| ≤ 2 * B ^ 9 * |x - y| := by
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hxi : x⁻¹ ≤ B ^ 3 := by simpa using one_div_le_one_div_of_le (by positivity) hx
  have hyi : y⁻¹ ≤ B ^ 3 := by simpa using one_div_le_one_div_of_le (by positivity) hy
  have he : x⁻¹ ^ 2 - y⁻¹ ^ 2 = (x⁻¹ + y⁻¹) * (x⁻¹ * y⁻¹) * (y - x) := by
    field_simp
    ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x⁻¹ + y⁻¹) * (x⁻¹ * y⁻¹)),
    abs_sub_comm y x]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ (B ^ 3 + B ^ 3) * (B ^ 3 * B ^ 3) :=
      mul_le_mul (add_le_add hxi hyi) (mul_le_mul hxi hyi (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

def estimate (Y : ι → Fin N → Ω → ℝ) (B : ℝ) (o : Ω) (i : ι) : ℝ :=
  (clip (B ^ 3)⁻¹ (empirical (Y i) o))⁻¹ ^ 2

def target (p : ι → ℝ) (i : ι) : ℝ := (p i)⁻¹ ^ 2

def sqerr (f g : ι → ℝ) : ℝ := ∑ i, (f i - g i) ^ 2

theorem parity_score (w : Ω → ℝ) (Y : ι → Fin N → Ω → ℝ) (p : ι → ℝ)
    (B : ℝ) (hb : 0 < B) (hn : 0 < N) (hw : Law w)
    (hy : ∀ i, Shots w (Y i) (p i)) (hp : ∀ i, (B ^ 3)⁻¹ ≤ p i ∧ p i ≤ 1) :
    ∑ o, w o * sqerr (estimate Y B o) (target p) ≤
      (2 * B ^ 9) ^ 2 * (Fintype.card ι / (N : ℝ)) := by
  unfold sqerr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (i : ι) : (∑ o, w o * (estimate Y B o i - target p i) ^ 2) ≤
      (2 * B ^ 9) ^ 2 * (1 / (N : ℝ)) := by
    calc
      _ ≤ (2 * B ^ 9) ^ 2 * ∑ o, w o * (empirical (Y i) o - p i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun o _ => ?_
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (hw.nonneg o)
        have hle := (inverse_square hb (le_max_left _ (min 1 (empirical (Y i) o)))
          (hp i).1).trans (mul_le_mul_of_nonneg_left (clip_error (hp i).1
            (hp i).2 (empirical (Y i) o)) (by positivity))
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
        rw [sq_abs, mul_pow, sq_abs] at hsq
        exact hsq
      _ ≤ _ := by
        rw [empirical_variance _ _ _ hw (hy i) hn]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity))
          (by positivity)
  apply (Finset.sum_le_sum fun i _ => h i).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms centered
#print axioms empirical_variance
#print axioms clip_error
#print axioms inverse_square
#print axioms parity_score


theorem least_squares (fit obs trueData : ι → ℝ)
    (hfit : sqerr fit obs ≤ sqerr trueData obs) :
    sqerr fit trueData ≤ 4 * sqerr obs trueData := by
  have ht : sqerr trueData obs = sqerr obs trueData := by
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ht] at hfit
  calc
    _ ≤ 2 * sqerr fit obs + 2 * sqerr obs trueData := by
      unfold sqerr
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [sq_nonneg (fit i - obs i - (obs i - trueData i))]
    _ ≤ _ := by linarith

/-- The finite-shot conclusion for a fit against arbitrary competitors.
The deterministic inverse and least-squares comparison are input properties.
The score error and risk estimates are derived from the raw sign observations. -/
theorem regular_risk (w : Ω → ℝ) (Y : ι → Fin N → Ω → ℝ) (p : ι → ℝ)
    (B C : ℝ) (hb : 0 < B) (hc : 0 ≤ C) (hn : 0 < N) (hw : Law w)
    (hy : ∀ i, Shots w (Y i) (p i)) (hp : ∀ i, (B ^ 3)⁻¹ ≤ p i ∧ p i ≤ 1)
    (fit : Ω → ι → ℝ) (loss : Ω → ℝ)
    (hfit : ∀ o, sqerr (fit o) (estimate Y B o) ≤ sqerr (target p) (estimate Y B o))
    (hloss : ∀ o, 0 ≤ loss o)
    (hinv : ∀ o, loss o ≤ C * Real.sqrt (sqerr (fit o) (target p))) :
    (∑ o, w o * loss o) ≤ 4 * B ^ 9 * C * Real.sqrt (Fintype.card ι / (N : ℝ)) := by
  have h2 (o : Ω) : (loss o) ^ 2 ≤ 4 * C ^ 2 * sqerr (estimate Y B o) (target p) := by
    have hs : 0 ≤ sqerr (fit o) (target p) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he := pow_le_pow_left₀ (hloss o) (hinv o) 2
    rw [mul_pow, Real.sq_sqrt hs] at he
    have ht := mul_le_mul_of_nonneg_left (least_squares _ _ _ (hfit o)) (sq_nonneg C)
    nlinarith only [he, ht]
  have hbnd : ∑ o, w o * (loss o) ^ 2 ≤
      (4 * B ^ 9 * C) ^ 2 * (Fintype.card ι / (N : ℝ)) := by
    calc
      _ ≤ 4 * C ^ 2 * ∑ o, w o * sqerr (estimate Y B o) (target p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun o _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (h2 o) (hw.nonneg o)
      _ ≤ 4 * C ^ 2 * ((2 * B ^ 9) ^ 2 * (Fintype.card ι / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (parity_score w Y p B hb hn hw hy hp) (by positivity)
      _ = _ := by ring
  have hh := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset Ω) hw.nonneg
    (fun o => mul_nonneg (hw.nonneg o) (sq_nonneg (loss o)))
  have hr (o : Ω) : Real.sqrt (w o) * Real.sqrt (w o * (loss o)^2) = w o * loss o := by
    rw [Real.sqrt_mul (hw.nonneg o), Real.sqrt_sq (hloss o), ← mul_assoc,
      Real.mul_self_sqrt (hw.nonneg o)]
  simp_rw [hr, hw.mass, Real.sqrt_one, one_mul] at hh
  have h := hh.trans (Real.sqrt_le_sqrt hbnd)
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 4 * B ^ 9 * C)] at h

#print axioms least_squares
#print axioms regular_risk


/-- A complete binary readout with one sign per coordinate. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

def bitMass (p : ℝ) (b : Bool) : ℝ := (1 + sign b * p) / 2

def iid (p : ι → ℝ) (a : ι → Bool) : ℝ := ∏ i, bitMass (p i) (a i)

def character (S : Finset ι) (a : ι → Bool) : ℝ := ∏ i ∈ S, sign (a i)

variable [DecidableEq ι]

def moment (w : (ι → Bool) → ℝ) (S : Finset ι) : ℝ := ∑ a, w a * character S a

theorem iid_law (p : ι → ℝ) (hp : ∀ i, -1 ≤ p i ∧ p i ≤ 1) : Law (iid p) := by
  classical
  constructor
  · intro a
    refine Finset.prod_nonneg fun i _ => ?_
    cases ha : a i <;> simp [bitMass, sign] <;> linarith [(hp i).1, (hp i).2]
  · have hh (i : ι) : ∑ b, bitMass (p i) b = 1 := by
      simp [bitMass, sign]
      ring
    have h := Fintype.prod_sum (ι := ι) (κ := fun _ => Bool) (fun i => bitMass (p i))
    simpa only [iid, hh, Finset.prod_const_one] using h.symm

theorem iid_moment (p : ι → ℝ) (S : Finset ι) :
    moment (iid p) S = ∏ i ∈ S, p i := by
  classical
  let g := fun i b => bitMass (p i) b * (if i ∈ S then sign b else 1)
  have hg (i : ι) : ∑ b, g i b = if i ∈ S then p i else 1 := by
    by_cases hi : i ∈ S <;> simp [g, bitMass, sign, hi] <;> ring
  have h := Fintype.prod_sum (ι := ι) (κ := fun _ => Bool) g
  simp_rw [hg, Fintype.prod_ite_mem] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [iid, g, Finset.prod_mul_distrib, Fintype.prod_ite_mem, character]

def readings (ι : Type*) (N : ℕ) (i : ι) (j : Fin N) (a : ι × Fin N → Bool) :
    ℝ := sign (a (i, j))

theorem iid_shots (p : ι → ℝ) (i : ι) :
    Shots (iid (fun u : ι × Fin N => p u.1)) (readings ι N i) (p i) := by
  classical
  constructor
  · intro j a
    unfold readings
    cases a (i, j) <;> simp [sign]
  · intro j
    simpa [moment, character, readings] using
      iid_moment (fun u : ι × Fin N => p u.1) {(i, j)}
  · intro j k hjk
    simpa [moment, character, readings, hjk, sq] using
      iid_moment (fun u : ι × Fin N => p u.1) {(i, j), (i, k)}

theorem iid_regular_risk (p : ι → ℝ) (B C : ℝ)
    (hb : 0 < B) (hc : 0 ≤ C) (hn : 0 < N)
    (hp : ∀ i, (B ^ 3)⁻¹ ≤ p i ∧ p i ≤ 1)
    (fit : (ι × Fin N → Bool) → ι → ℝ) (loss : (ι × Fin N → Bool) → ℝ)
    (hfit : ∀ o, sqerr (fit o) (estimate (readings ι N) B o) ≤
      sqerr (target p) (estimate (readings ι N) B o))
    (hloss : ∀ o, 0 ≤ loss o)
    (hinv : ∀ o, loss o ≤ C * Real.sqrt (sqerr (fit o) (target p))) :
    (∑ o, iid (fun u : ι × Fin N => p u.1) o * loss o) ≤
      4 * B ^ 9 * C * Real.sqrt (Fintype.card ι / (N : ℝ)) := by
  have h (u : ι × Fin N) : -1 ≤ p u.1 ∧ p u.1 ≤ 1 := by
    have hz : 0 < (B ^ 3)⁻¹ := by positivity
    exact ⟨le_trans (by linarith) (hp u.1).1,
      (hp u.1).2⟩
  exact regular_risk _ _ p B C hb hc hn (iid_law _ h) (iid_shots p) hp fit loss hfit hloss hinv

#print axioms iid_law
#print axioms iid_moment
#print axioms iid_shots
#print axioms iid_regular_risk


theorem character_orthogonality (a b : ι → Bool) :
    (∑ S : Finset ι, character S a * character S b) =
      if a = b then (2 : ℝ) ^ Fintype.card ι else 0 := by
  have h := Fintype.prod_add (fun i => sign (a i) * sign (b i)) (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib] at h
  unfold character
  rw [← h]
  by_cases he : a = b
  · subst b
    have hh (i : ι) : sign (a i) * sign (a i) + 1 = (2 : ℝ) := by
      cases a i <;> norm_num [sign]
    simp [hh]
  · rw [ite_eq_right he]
    have hn : ∃ i, a i ≠ b i := by
      by_contra! hn
      exact he (funext hn)
    obtain ⟨i, hi⟩ := hn
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases ha : a i <;> cases hb : b i <;> simp [ha, hb, sign] at hi ⊢

/-- The entire sign law follows from all subset-product expectations. -/
theorem walsh (w : (ι → Bool) → ℝ) (a : ι → Bool) :
    w a = (∑ S : Finset ι, moment w S * character S a) / (2 : ℝ) ^ Fintype.card ι := by
  rw [eq_div_iff (by positivity)]
  unfold moment
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, character_orthogonality]
  simp

theorem equal_sign_laws (p q : (ι → Bool) → ℝ)
    (he : ∀ S, moment p S = moment q S) : p = q := by
  funext a
  rw [walsh p a, walsh q a]
  simp_rw [he]

theorem all_odd (p : (ι → Bool) → ℝ) :
    p (fun _ => false) = (∑ S : Finset ι, moment p S * (-1 : ℝ) ^ S.card) /
      (2 : ℝ) ^ Fintype.card ι := by
  rw [walsh p (fun _ => false)]
  simp [character, sign]

#print axioms character_orthogonality
#print axioms walsh
#print axioms equal_sign_laws
#print axioms all_odd


/-- A uniform moment discrepancy transfers to every individual sign atom. -/
theorem atom_bound (p q : (ι → Bool) → ℝ) (ε : ℝ)
    (h : ∀ S, |moment p S - moment q S| ≤ ε) (a : ι → Bool) :
    |p a - q a| ≤ ε := by
  have hpos : 0 < (2 : ℝ) ^ Fintype.card ι := by positivity
  rw [walsh p a, walsh q a, ← sub_div, abs_div, abs_of_pos hpos,
    div_le_iff₀ hpos, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hs (S : Finset ι) : |character S a| = 1 := by
    rw [character, Finset.abs_prod]
    exact Finset.prod_eq_one fun i _ => by cases a i <;> norm_num [sign]
  calc
    _ ≤ ∑ _ : Finset ι, ε := by
      refine Finset.sum_le_sum fun S _ => ?_
      rw [← sub_mul, abs_mul, hs, mul_one]
      exact h S
    _ = _ := by simp [Fintype.card_finset, mul_comm]

/-- The leading all-odd contrast, retaining a rigorous uniform error. -/
theorem odd_contrast [Nonempty ι] (p q : (ι → Bool) → ℝ) (c ε : ℝ)
    (h : ∀ S, |moment p S - moment q S - c * ((-1 : ℝ) ^ S.card - 1)| ≤ ε) :
    |p (fun _ => false) - q (fun _ => false) - c| ≤ ε := by
  let o : ι → Bool := fun _ => false
  let e : ι → Bool := fun _ => true
  let r := fun a => q a + (if o = a then c else 0) - (if e = a then c else 0)
  have hr (S : Finset ι) : moment r S = moment q S + c * ((-1 : ℝ) ^ S.card - 1) := by
    simp only [r, moment, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [o, e, character, sign]
    ring
  have hb : ∀ S, |moment p S - moment r S| ≤ ε := by
    intro S
    rw [hr, ← sub_sub]
    exact h S
  have hne : e ≠ o := by
    intro h'
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h'' := congrFun h' i
    simp [o, e] at h''
  have ht := atom_bound p r ε hb o
  simpa [r, hne, sub_add_eq_sub_sub] using ht

#print axioms atom_bound
#print axioms odd_contrast


section Compact
variable {X : Type*} [TopologicalSpace X]

omit [DecidableEq ι] in
/-- The compact separation margin follows from the reference-fiber condition,
even if the set of separated pairs is empty. -/
theorem compact_margin (A K : Set X) (ha : IsCompact A) (hk : IsCompact K)
    (F : X → ι → ℝ) (hf : ∀ i, Continuous (fun x => F x i))
    (d : X × X → ℝ) (hd : Continuous d) (r : ℝ) (hr : 0 < r)
    (huniq : ∀ x ∈ A, ∀ y ∈ K, F x = F y → d (x,y) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, ∀ y ∈ K, r ≤ d (x,y) →
      δ ≤ Real.sqrt (sqerr (F x) (F y)) := by
  let g := fun xy : X × X => Real.sqrt (sqerr (F xy.1) (F xy.2))
  have hg : Continuous g := by
    apply Real.continuous_sqrt.comp
    exact continuous_finsetSum _ fun i _ =>
      (((hf i).comp continuous_fst).sub ((hf i).comp continuous_snd)).pow 2
  have hc := (ha.prod hk).inter_right (isClosed_le (continuous_const (y := r)) hd)
  have hp : ∀ z ∈ (A ×ˢ K) ∩ {z | r ≤ d z}, 0 < g z := by
    rintro ⟨x,y⟩ ⟨⟨hx,hy⟩, hxy⟩
    have hne : ∃ i, F x i ≠ F y i := by
      by_contra! hh
      exact (hr.trans_le hxy).ne' (huniq x hx y hy (funext hh))
    obtain ⟨i, hi⟩ := hne
    apply Real.sqrt_pos.mpr
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  obtain ⟨δ,hδ,hh⟩ := hc.exists_forall_le' hg.continuousOn hp
  exact ⟨δ,hδ, fun x hx y hy h => hh (x,y) ⟨⟨hx,hy⟩,h⟩⟩

omit [DecidableEq ι] in
theorem least_squares_exists (K : Set X) (hk : IsCompact K) (hne : K.Nonempty)
    (F : X → ι → ℝ) (hf : ∀ i, Continuous (fun x => F x i)) (z : ι → ℝ) :
    ∃ y ∈ K, ∀ x ∈ K, sqerr (F y) z ≤ sqerr (F x) z := by
  have he : Continuous (fun x => sqerr (F x) z) :=
    continuous_finsetSum _ fun i _ => ((hf i).sub continuous_const).pow 2
  obtain ⟨y,hy,hm⟩ := hk.exists_isMinOn hne he.continuousOn
  exact ⟨y,hy,fun _ h => hm h⟩

/-- A common least-squares estimator attains the bound at every regular reference.
It is chosen before the true reference and its parity probabilities. -/
theorem compact_risk (K : Set X) (hk : IsCompact K) (hne : K.Nonempty)
    (F : X → ι → ℝ) (hf : ∀ i, Continuous (fun x => F x i))
    (d : X × X → ℝ) (B C : ℝ) (hb : 0 < B) (hc : 0 ≤ C) (hn : 0 < N) :
    ∃ estimator : (ι × Fin N → Bool) → X, (∀ o, estimator o ∈ K) ∧
    ∀ x ∈ K, ∀ p : ι → ℝ, F x = target p →
      (∀ i, (B ^ 3)⁻¹ ≤ p i ∧ p i ≤ 1) →
      (∀ y ∈ K, 0 ≤ d (x,y) ∧ d (x,y) ≤ C * Real.sqrt (sqerr (F y) (F x))) →
      (∑ o, iid (fun u : ι × Fin N => p u.1) o * d (x,estimator o)) ≤
        4 * B ^ 9 * C * Real.sqrt (Fintype.card ι / (N : ℝ)) := by
  choose estimator hmem hopt using fun o =>
    least_squares_exists K hk hne F hf (estimate (readings ι N) B o)
  refine ⟨estimator, hmem, ?_⟩
  intro x hx p he hp hd
  refine iid_regular_risk p B C hb hc hn hp (fun o => F (estimator o))
    (fun o => d (x,estimator o)) ?_ (fun o => (hd _ (hmem o)).1) ?_
  · intro o
    rw [← he]
    exact hopt o x hx
  · intro o
    rw [← he]
    exact (hd _ (hmem o)).2

#print axioms compact_margin
#print axioms least_squares_exists
#print axioms compact_risk
end Compact


section Testing

variable {X : Type*} [Fintype X]

def repeatMass (p : X → ℝ) (a : Fin N → X) : ℝ := ∏ i, p (a i)

theorem repeat_sum (p : X → ℝ) :
    ∑ a : Fin N → X, repeatMass p a = (∑ x, p x) ^ N := by
  simpa [repeatMass] using
    (Fintype.prod_sum (ι := Fin N) (κ := fun _ => X) (fun _ => p)).symm

/-- A test may be randomized. Its value is the conditional probability of
reporting the plus hypothesis given the complete transcript. -/
def rejectPlus (p : X → ℝ) (test : (Fin N → X) → ℝ) : ℝ :=
  ∑ a, repeatMass p a * (1 - test a)

def acceptPlus (q : X → ℝ) (test : (Fin N → X) → ℝ) : ℝ :=
  ∑ a, repeatMass q a * test a

theorem testing_lower (p q : X → ℝ) (hp : Law p) (hq : Law q)
    (test : (Fin N → X) → ℝ) (ht : ∀ a, 0 ≤ test a ∧ test a ≤ 1) :
    1 - (N : ℝ) * (∑ x, |p x - q x|) ≤ rejectPlus p test + acceptPlus q test := by
  let r := fun x => min (p x) (q x)
  have hr : ∀ x, 0 ≤ r x := fun x => le_min (hp.nonneg x) (hq.nonneg x)
  have hm : 1 - ∑ x, |p x - q x| ≤ ∑ x, r x := by
    rw [← hp.mass, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => le_min (sub_le_self _ (abs_nonneg _)) ?_
    linarith [le_abs_self (p x - q x)]
  have hn : 0 ≤ ∑ x, r x := Finset.sum_nonneg fun i _ => hr i
  have hh := one_add_mul_le_pow (a := (∑ x, r x) - 1) (by linarith) N
  rw [add_sub_cancel] at hh
  calc
    _ ≤ (∑ x, r x) ^ N := by
      nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    _ = ∑ a : Fin N → X, repeatMass r a := (repeat_sum r).symm
    _ ≤ _ := by
      rw [rejectPlus, acceptPlus, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have h₁ : repeatMass r a ≤ repeatMass p a :=
        Finset.prod_le_prod₀ (fun i _ => hr _) (fun i _ => min_le_left _ _)
      have h₂ : repeatMass r a ≤ repeatMass q a :=
        Finset.prod_le_prod₀ (fun i _ => hr _) (fun i _ => min_le_right _ _)
      nlinarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (ht a).2),
        mul_le_mul_of_nonneg_right h₂ (ht a).1]

variable [DecidableEq X]

def eventTest (x : X) (a : Fin N → X) : ℝ :=
  1 - ∏ i, if a i = x then (0 : ℝ) else 1

omit [Fintype X] in
theorem event_valid (x : X) (a : Fin N → X) :
    0 ≤ eventTest x a ∧ eventTest x a ≤ 1 := by
  have h₁ (i : Fin N) : 0 ≤ (if a i = x then (0 : ℝ) else 1) := by split <;> norm_num
  have h₂ (i : Fin N) : (if a i = x then (0 : ℝ) else 1) ≤ 1 := by split <;> norm_num
  exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun i _ => h₁ i) (fun i _ => h₂ i)),
    sub_le_self _ (Finset.prod_nonneg fun i _ => h₁ i)⟩

theorem miss_event (p : X → ℝ) (hp : Law p) (x : X) :
    rejectPlus p (eventTest (N := N) x) = (1 - p x) ^ N := by
  let r := fun j => p j * (if j = x then (0 : ℝ) else 1)
  have h : ∑ j, r j = 1 - p x := by
    have hh (j : X) : r j = p j - (if j = x then p j else 0) := by
      by_cases e : j = x <;> simp [r, e]
    simp_rw [hh]
    simp [Finset.sum_sub_distrib, hp.mass]
  rw [← h, ← repeat_sum]
  simp only [rejectPlus, eventTest, repeatMass, r, sub_sub_cancel, Finset.prod_mul_distrib]

theorem false_alarm (q : X → ℝ) (hq : Law q) (x : X) :
    acceptPlus q (eventTest (N := N) x) ≤ (N : ℝ) * q x := by
  have he : acceptPlus q (eventTest (N := N) x) + rejectPlus q (eventTest (N := N) x) = 1 := by
    rw [acceptPlus, rejectPlus, ← Finset.sum_add_distrib]
    simp_rw [← mul_add, add_sub_cancel, mul_one]
    rw [repeat_sum, hq.mass, one_pow]
  have hl : q x ≤ 1 := (Finset.single_le_sum (fun i _ => hq.nonneg i)
    (Finset.mem_univ x)).trans_eq hq.mass
  have hh := one_add_mul_le_pow (a := -q x) (by linarith) N
  rw [← sub_eq_add_neg] at hh
  rw [miss_event q hq] at he
  linarith

#print axioms repeat_sum
#print axioms testing_lower
#print axioms event_valid
#print axioms miss_event
#print axioms false_alarm
end Testing


theorem miss_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hn : 3 ≤ (N : ℝ) * x) :
    (1 - x) ^ N ≤ 1 / 4 := by
  have hh := one_add_mul_le_pow (a := x) (by linarith) N
  have hn' : 4 ≤ (1 + x) ^ N := by linarith
  have hle : ((1 - x) * (1 + x)) ^ N ≤ 1 :=
    pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hu) (by linarith)) (by nlinarith)
  rw [mul_pow] at hle
  have h := (mul_le_mul_of_nonneg_left hn' (pow_nonneg (sub_nonneg.mpr hu) N)).trans hle
  linarith

/-- Uniform cell bound from the leading cycle moment contrast, with
u = t^ℓ and a remainder at most u for sufficiently small t. -/
theorem cycle_cell_bound (p q : (ι → Bool) → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (h : ∀ S, |moment p S - moment q S - 4 * u * ((-1 : ℝ) ^ S.card - 1)| ≤ u)
    (a : ι → Bool) : |p a - q a| ≤ 9 * u := by
  apply atom_bound
  intro S
  have hsign : |(-1 : ℝ) ^ S.card| = 1 := by simp
  have hr := abs_le.mp (h S)
  have hs := abs_le.mp hsign.le
  rw [abs_le]
  constructor <;> nlinarith [hr.1, hr.2, hs.1, hs.2]

/-- Necessary shot budget for any full-vector decision rule with both
errors at most one quarter. -/
theorem cycle_necessary (p q : (ι → Bool) → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hp : Law p) (hq : Law q)
    (h : ∀ S, |moment p S - moment q S - 4 * u * ((-1 : ℝ) ^ S.card - 1)| ≤ u)
    (test : (Fin N → ι → Bool) → ℝ) (ht : ∀ a, 0 ≤ test a ∧ test a ≤ 1)
    (h₁ : rejectPlus p test ≤ 1 / 4) (h₂ : acceptPlus q test ≤ 1 / 4) :
    1 / 2 ≤ (N : ℝ) * (2 ^ Fintype.card ι * (9 * u)) := by
  have hl := testing_lower p q hp hq test ht
  have hsum : (∑ a, |p a - q a|) ≤ 2 ^ Fintype.card ι * (9 * u) := by
    apply (Finset.sum_le_sum (fun a _ => cycle_cell_bound p q u hu h a)).trans
    simp
  linarith [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- Sufficient shot budget for the all-odd test. The minus all-odd bound and
the leading moment contrast are separate analytic inputs. -/
theorem cycle_sufficient [Nonempty ι] (p q : (ι → Bool) → ℝ) (u v : ℝ)
    (hp : Law p) (hq : Law q)
    (h : ∀ S, |moment p S - moment q S - 4 * u * ((-1 : ℝ) ^ S.card - 1)| ≤ u)
    (hsmall : q (fun _ => false) ≤ v)
    (hu : 1 ≤ (N : ℝ) * u) (hv : (N : ℝ) * v ≤ 1 / 4) :
    rejectPlus p (eventTest (N := N) (fun _ => false)) ≤ 1 / 4 ∧
    acceptPlus q (eventTest (N := N) (fun _ => false)) ≤ 1 / 4 := by
  let o := fun _ : ι => false
  have hl := (abs_le.mp (odd_contrast p q (4 * u) u h)).1
  have hb : 3 * u ≤ p o := by linarith [hq.nonneg o]
  have hup : p o ≤ 1 := (Finset.single_le_sum (fun i _ => hp.nonneg i)
    (Finset.mem_univ o)).trans_eq hp.mass
  constructor
  · rw [miss_event p hp]
    exact miss_bound (hp.nonneg o) hup
      (by linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  · exact (false_alarm q hq o).trans
      ((mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg N)).trans hv)

#print axioms miss_bound
#print axioms cycle_cell_bound
#print axioms cycle_necessary
#print axioms cycle_sufficient


/-- Squared Hellinger distance in the sum-of-squares convention. -/
def hellingerSq (p q : (ι → Bool) → ℝ) : ℝ :=
  ∑ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2

theorem root_contrast {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg a)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg b)]

theorem cycle_hellinger [Nonempty ι] (p q : (ι → Bool) → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hp : Law p) (hq : Law q)
    (h : ∀ S, |moment p S - moment q S - 4 * u * ((-1 : ℝ) ^ S.card - 1)| ≤ u)
    (hs : q (fun _ => false) ≤ u / 4) :
    u ≤ hellingerSq p q ∧ hellingerSq p q ≤ 2 ^ Fintype.card ι * (9 * u) := by
  let o := fun _ : ι => false
  have hl := (abs_le.mp (odd_contrast p q (4 * u) u h)).1
  have ha : 3 * u ≤ p o := by linarith [hq.nonneg o]
  have h₁ : 3 / 2 * Real.sqrt u ≤ Real.sqrt (p o) := by
    nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt (hp.nonneg o), ha, hu,
      Real.sqrt_nonneg (p o), Real.sqrt_nonneg u]
  have h₂ : Real.sqrt (q o) ≤ 1 / 2 * Real.sqrt u := by
    nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt (hq.nonneg o), hs,
      Real.sqrt_nonneg (q o), Real.sqrt_nonneg u]
  have hg : Real.sqrt u ≤ Real.sqrt (p o) - Real.sqrt (q o) := by linarith
  constructor
  · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg u) hg 2
    rw [Real.sq_sqrt hu] at hsq
    exact hsq.trans (Finset.single_le_sum (fun a _ =>
      sq_nonneg (Real.sqrt (p a) - Real.sqrt (q a))) (Finset.mem_univ o))
  · unfold hellingerSq
    apply (Finset.sum_le_sum (fun a _ =>
      (root_contrast (hp.nonneg a) (hq.nonneg a)).trans
        (cycle_cell_bound p q u hu h a))).trans
    simp

#print axioms root_contrast
#print axioms cycle_hellinger

end TinyParity
