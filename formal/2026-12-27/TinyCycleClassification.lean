import Mathlib
/- Existing exact proof body reused from CycleSaturatedClassification.lean, prior Gaussian project. -/
namespace ScalarInverse
open Function
noncomputable section
variable {S : Type*}

/-- On a simple cyclic successor graph, a non-backtracking forward step
forces every orbit site to move forward. Here both the successor bijection
and its single orbit are explicit hypotheses; the proof is exact. -/
theorem forward_cycle_forced (c : Equiv.Perm S) (f : S→S) (hinj : Injective f)
    (hfixed : ∀ x,c x≠x) (h2 : ∀ x,c (c x)≠x)
    (hadj : ∀ x,f x=x ∨ f x=c x ∨ f x=c.symm x)
    (x : S) (hf : f x=c x) (hback : f (c x)≠x)
    (hreach : ∀ y,∃ n : ℕ,(c : S→S)^[n] x=y) : f= c := by
  have hnext : f (c x)=c (c x) := by
    rcases hadj (c x) with h|h|h
    · exact False.elim (hfixed x ((hinj (hf.trans h.symm)).symm))
    · exact h
    · exact False.elim (hback (h.trans (c.symm_apply_apply x)))
  have hstep (y:S) (h0 : f y=c y) (h1 : f (c y)=c (c y)) : f (c (c y))=c (c (c y)) := by
    rcases hadj (c (c y)) with h|h|h
    · exact False.elim (hfixed (c y) ((hinj (h1.trans h.symm)).symm))
    · exact h
    · have hh : f (c (c y))=c y := h.trans (c.symm_apply_apply (c y))
      exact False.elim (h2 y (hinj (hh.trans h0.symm)))
  have hi : ∀ n : ℕ, f ((c:S→S)^[n] x)=c ((c:S→S)^[n] x) ∧
      f (c ((c:S→S)^[n] x))=c (c ((c:S→S)^[n] x)) := by
    intro n
    induction n with
    | zero => exact ⟨hf,hnext⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨ih.2,hstep _ ih.1 ih.2⟩
  funext y
  obtain ⟨n,rfl⟩ := hreach y
  exact (hi n).1

/-- Every adjacent permutation on a simple cyclic graph consists solely
of fixed points and disjoint backtracks, or is the full oriented cycle
in one of the two directions. -/
theorem cycle_saturated_trichotomy (c : Equiv.Perm S) (f : S → S) (hinj : Injective f)
    (hfixed : ∀ x,c x≠x) (h2 : ∀ x,c (c x)≠x)
    (hadj : ∀ x,f x=x ∨ f x=c x ∨ f x=c.symm x)
    (hreach : ∀ x y,∃ n : ℕ,(c : S→S)^[n] x=y)
    (hrevr : ∀ x y,∃ n : ℕ,(c.symm : S→S)^[n] x=y) :
    (∀ x,f (f x)=x) ∨ f=c ∨ f=c.symm := by
  by_cases h : ∀ x,f (f x)=x
  · exact Or.inl h
  · push Not at h
    obtain ⟨x,hx⟩ := h
    rcases hadj x with hfx|hfx|hfx
    · exact False.elim (hx (by rw [hfx,hfx]))
    · exact Or.inr (Or.inl (forward_cycle_forced c f hinj hfixed h2 hadj x hfx (by simpa [hfx] using hx) (hreach x)))
    · have hfixed' : ∀ x,c.symm x≠x := by
        intro y h; exact hfixed y (by simpa using congrArg c h.symm)
      have h2' : ∀ x,c.symm (c.symm x)≠x := by
        intro y h
        have h' := congrArg (fun z=>c (c z)) h
        exact h2 y (by simpa using h'.symm)
      have hadj' : ∀ y,f y=y ∨ f y=c.symm y ∨ f y=c.symm.symm y := by
        intro y; simpa [or_comm] using hadj y
      exact Or.inr (Or.inr (forward_cycle_forced c.symm f hinj hfixed' h2' hadj' x hfx (by simpa [hfx] using hx) (hrevr x)))

#print axioms forward_cycle_forced
#print axioms cycle_saturated_trichotomy
end
end ScalarInverse
