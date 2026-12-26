import TinyCycleClassification

namespace TinyGaussian
open Matrix Finset Function
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def flipEdge (M : Matrix I I ℝ) (a b : I) : Matrix I I ℝ :=
  fun i j => if (i=a ∧ j=b) ∨ (i=b ∧ j=a) then -M i j else M i j

def flipArrows (p : Equiv.Perm I) (a b : I) : Finset I :=
  univ.filter fun i => (p i=a ∧ i=b) ∨ (p i=b ∧ i=a)

theorem flip_product (M : Matrix I I ℝ) (a b : I) (p : Equiv.Perm I) :
    (∏ i, flipEdge M a b (p i) i) =
      (-1:ℝ)^(flipArrows p a b).card * ∏ i,M (p i) i := by
  calc
    _ = ∏ i, ((if (p i=a ∧ i=b) ∨ (p i=b ∧ i=a) then (-1:ℝ) else 1) * M (p i) i) := by
      apply prod_congr rfl
      intro i _
      simp [flipEdge]
    _ = _ := by
      rw [prod_mul_distrib, ←prod_filter, prod_const]
      rfl

theorem involutive_flip_card (p : Equiv.Perm I) (a b : I) (hab : a≠b)
    (hp : ∀ i,p (p i)=i) :
    (flipArrows p a b).card=0 ∨ (flipArrows p a b).card=2 := by
  by_cases h : p a=b
  · have hb : p b=a := by rw [←h,hp]
    have he : flipArrows p a b={a,b} := by
      ext i
      simp only [flipArrows,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · rintro (⟨_,hi⟩|⟨_,hi⟩)
        · exact Or.inr hi
        · exact Or.inl hi
      · rintro (rfl|rfl)
        · exact Or.inr ⟨h,rfl⟩
        · exact Or.inl ⟨hb,rfl⟩
    right
    rw [he,card_insert_of_notMem (by simp [hab]),card_singleton]
  · have hb : p b≠a := fun he=>h (by rw [←he,hp])
    have he : flipArrows p a b=∅ := by
      ext i
      simp only [flipArrows,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      rintro (⟨hp,hi⟩|⟨hp,hi⟩)
      · exact hb (by simpa [hi] using hp)
      · exact h (by simpa [hi] using hp)
    left
    simp [he]

theorem forward_flip_card (c : Equiv.Perm I) (a : I)
    (h2 : c (c a)≠a) :
    (flipArrows c a (c a)).card=1 := by
  have he : flipArrows c a (c a)={a} := by
    ext i
    simp only [flipArrows,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro (⟨h,hi⟩|⟨_,hi⟩)
      · exact False.elim (h2 (by simpa [hi] using h))
      · exact hi
    · rintro rfl
      exact Or.inr ⟨rfl,rfl⟩
  simp [he]

theorem reverse_flip_card (c : Equiv.Perm I) (a : I)
    (h2 : c (c a)≠a) :
    (flipArrows c.symm a (c a)).card=1 := by
  have he : flipArrows c.symm a (c a)={c a} := by
    ext i
    simp only [flipArrows,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro (⟨_,hi⟩|⟨h,hi⟩)
      · exact hi
      · exact False.elim (h2 (by simpa [hi] using (congrArg c h).symm))
    · rintro rfl
      exact Or.inl ⟨c.symm_apply_apply a,rfl⟩
  simp [he]

/-- All diagonal/backtrack terms cancel in an actual scalar determinant edge
reflection, while only the two oriented full cycle terms change sign. -/
theorem cycle_det_flip (M : Matrix I I ℝ) (c : Equiv.Perm I) (a : I)
    (hfixed : ∀ x,c x≠x) (h2 : ∀ x,c (c x)≠x)
    (hreach : ∀ x y,∃ n : ℕ,(c : I→I)^[n] x=y)
    (hrevr : ∀ x y,∃ n : ℕ,(c.symm : I→I)^[n] x=y)
    (hgraph : ∀ i j,M j i≠0 → j=i ∨ j=c i ∨ j=c.symm i) :
    (flipEdge M a (c a)).det-M.det =
      -2 * ((Equiv.Perm.sign c • ∏ i,M (c i) i) +
        (Equiv.Perm.sign c.symm • ∏ i,M (c.symm i) i)) := by
  classical
  have hne : c ≠ c.symm := by
    intro h
    exact h2 a (by rw [show c (c a)=c.symm (c a) from congrArg (fun p:Equiv.Perm I=>p (c a)) h];simp)
  have ht (p : Equiv.Perm I) :
      Equiv.Perm.sign p • (∏ i,flipEdge M a (c a) (p i) i) -
        Equiv.Perm.sign p • (∏ i,M (p i) i) =
      (if p=c ∨ p=c.symm then -2*(Equiv.Perm.sign p • ∏ i,M (p i) i) else 0) := by
    rw [flip_product]
    by_cases hpc : p=c
    · subst p
      simp only [forward_flip_card c a (h2 a),pow_one,neg_one_mul,smul_neg,
        true_or,ite_eq_left True.intro]
      ring
    · by_cases hpr : p=c.symm
      · subst p
        simp only [reverse_flip_card c a (h2 a),pow_one,neg_one_mul,smul_neg,
          or_true,ite_eq_left True.intro]
        ring
      · rw [ite_eq_right (not_or.mpr ⟨hpc,hpr⟩)]
        by_cases hn : (∏ i,M (p i) i)=0
        · rw [hn,mul_zero,smul_zero,sub_self]
        · have hadj : ∀ i,p i=i ∨ p i=c i ∨ p i=c.symm i := by
            intro i
            apply hgraph
            intro hz
            exact hn (prod_eq_zero (mem_univ i) hz)
          rcases ScalarInverse.cycle_saturated_trichotomy c p p.injective hfixed h2 hadj hreach hrevr with hi|hc|hr
          · rcases involutive_flip_card p a (c a) (Ne.symm (hfixed a)) hi with h|h
            · simp [h]
            · norm_num [h]
          · exact False.elim (hpc (Equiv.ext fun i => congrFun hc i))
          · exact False.elim (hpr (Equiv.ext fun i => congrFun hr i))
  rw [Matrix.det_apply,Matrix.det_apply,←sum_sub_distrib]
  simp_rw [ht]
  rw [←sum_filter]
  have he : (univ.filter fun p:Equiv.Perm I=>p=c ∨ p=c.symm)={c,c.symm} := by
    ext p
    simp
  rw [he,sum_insert (by simp [hne]),sum_singleton]
  ring

#print axioms cycle_det_flip
end
end TinyGaussian
