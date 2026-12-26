import CayleyCycleDet

namespace TinyGaussian
open Matrix Finset Function Equiv.Perm
noncomputable section

theorem rotate_fixed_free {n : ℕ} (hn : 2≤n) (x:Fin n) :
    finRotate n x ≠ x := by
  have hs : x ∈ Equiv.Perm.support (finRotate n) := by rw [support_finRotate_of_le hn]; simp
  exact Equiv.Perm.mem_support.mp hs

theorem rotate_no_backtrack {n : ℕ} (hn : 3≤n) (x:Fin n) :
    finRotate n (finRotate n x) ≠ x := by
  have hc := isCycle_finRotate_of_le (show 2≤n by omega)
  have hs := rotate_fixed_free (show 2≤n by omega) x
  intro h
  have H := hc.eq_swap_of_apply_apply_eq_self hs h
  have Hs := congrArg Equiv.Perm.support H
  rw [support_finRotate_of_le (show 2≤n by omega)] at Hs
  have hcard := congrArg Finset.card Hs
  rw [card_univ,Fintype.card_fin,card_support_swap hs.symm] at hcard
  omega

theorem rotate_reaches {n : ℕ} (hn : 2≤n) (x y:Fin n) :
    ∃ k : ℕ,(finRotate n : Fin n→Fin n)^[k] x=y := by
  obtain ⟨k,hk⟩ := (isCycle_finRotate_of_le hn).exists_pow_eq
    (rotate_fixed_free hn x) (rotate_fixed_free hn y)
  refine ⟨k,?_⟩
  rw [←Equiv.Perm.coe_pow]
  exact hk

theorem rotate_reverse_reaches {n : ℕ} (hn : 2≤n) (x y:Fin n) :
    ∃ k : ℕ,((finRotate n).symm : Fin n→Fin n)^[k] x=y := by
  have hfree (a:Fin n) : (finRotate n).symm a≠a := by
    intro h
    apply rotate_fixed_free hn a
    calc
      finRotate n a = finRotate n ((finRotate n).symm a) := congrArg (finRotate n) h.symm
      _ = a := (finRotate n).apply_symm_apply a
  have hc : IsCycle (finRotate n).symm := (isCycle_finRotate_of_le hn).inv
  obtain ⟨k,hk⟩:=hc.exists_pow_eq (hfree x) (hfree y)
  refine ⟨k,?_⟩
  rw [←Equiv.Perm.coe_pow]
  exact hk

/-- Arbitrary diagonal plus a uniformly weighted scalar cycle. -/
def cycleLoaded {n:ℕ} (d : Fin n→ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i=j then d i else
    if i=finRotate n j ∨ i=(finRotate n).symm j then -t else 0

theorem cycle_loaded_contrast {n:ℕ} (hn : 3≤n) (he : Even n)
    (d : Fin n→ℝ) (t : ℝ) (a : Fin n) :
    (flipEdge (cycleLoaded d t) a (finRotate n a)).det -
       (cycleLoaded d t).det = 4*t^n := by
  let c:=finRotate n
  have hfixed : ∀ x,c x≠x := rotate_fixed_free (show 2≤n by omega)
  have h2 : ∀ x,c (c x)≠x := rotate_no_backtrack hn
  have hf : ∀ i,cycleLoaded d t (c i) i=-t := by
    intro i
    change (if c i=i then d (c i) else if c i=c i ∨ c i=c.symm i then -t else 0)=-t
    rw [ite_eq_right (hfixed i)]
    simp
  have hr : ∀ i,cycleLoaded d t (c.symm i) i=-t := by
    intro i
    have hh : c.symm i≠i := by
      intro h
      exact hfixed i (by simpa using (congrArg c h).symm)
    change (if c.symm i=i then d (c.symm i) else if c.symm i=c i ∨ c.symm i=c.symm i then -t else 0)=-t
    rw [ite_eq_right hh]
    simp
  have h := cycle_det_flip (cycleLoaded d t) c a hfixed h2
    (rotate_reaches (show 2≤n by omega)) (rotate_reverse_reaches (show 2≤n by omega))
    (fun i j hj=>by
      by_cases hi:j=i
      · exact Or.inl hi
      · right
        by_contra hno
        apply hj
        change (if j=i then d j else if j=c i ∨ j=c.symm i then -t else 0)=0
        rw [ite_eq_right hi,ite_eq_right hno])
  simp_rw [hf,hr,prod_const,card_univ,Fintype.card_fin] at h
  have ho : Odd (n-1) := by
    obtain ⟨k,hk⟩:=he
    refine ⟨k-1,?_⟩
    omega
  have hsg : Equiv.Perm.sign c=-1 := by simp [c,sign_finRotate,ho.neg_one_pow]
  have hsgr : Equiv.Perm.sign c.symm=-1 := by
    simpa [Equiv.Perm.sign_symm] using hsg
  rw [hsg,hsgr,he.neg_pow] at h
  change (flipEdge (cycleLoaded d t) a (c a)).det - (cycleLoaded d t).det = _
  calc
    _ = -2 * ((-1 : ℤˣ) • t^n + (-1 : ℤˣ) • t^n) := h
    _ = _ := by simp; ring

#print axioms cycle_loaded_contrast
end
end TinyGaussian
