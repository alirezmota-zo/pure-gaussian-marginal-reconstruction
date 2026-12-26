import ModularReadings

/-!
# R11 singleton, retained and kept row families

The definitions Cuts, Data, tiny, Count, Retained and LowerBounds are
the corresponding R11 definitions from Ali Reza Motavalli's archived
MatchingJets, Observable, Supply and Lower modules (see ChartDerivations).
They are repeated in this namespace to avoid importing the entire archive.
Formal development assisted by Astra (OpenAI Codex).
-/

set_option autoImplicit false
noncomputable section
namespace TinyGeneric

abbrev Cuts (ι : Type) := {s : Finset ι // s.card ≤ 3}
abbrev Data (ι : Type) := Cuts ι → ℝ

variable {σ ι : Type}

def tiny (i : ι) : Cuts ι := ⟨{i},by simp⟩

def Count (ι : Type) [Fintype ι] (m : ℕ) : Prop :=
  m + 3 * Fintype.card ι = Fintype.card ι * Fintype.card ι + Fintype.card ι

def Retained (p : Data ι) (m : ℕ) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∃ r : ℕ, r + 4 = m ∧ ∃ l : Fin r → Cuts ι,
    (∀ k, i ∈ (l k).val ↔ j ∈ (l k).val) ∧ AlgebraicIndependent ℚ (fun k => p (l k))

variable [Fintype ι] [DecidableEq ι]

def LowerBounds (p : Data ι) : Prop :=
  AlgebraicIndependent ℚ (fun i : ι => p (tiny i)) ∧
  ∃ m : ℕ, Count ι m ∧ Retained p m ∧ ∃ s : Fin m → Cuts ι, AlgebraicIndependent ℚ (fun k => p (s k))

/-- Each pair may select different rows, columns and a different witness
point. In all three tests the selected rows must be kept. -/
def RankTests (keep : Cuts ι → Bool) (f : Cuts ι → Reading σ) : Prop :=
  (∀ i, keep (tiny i) = true) ∧ Witness (fun i => f (tiny i)) ∧
  ∃ m, Count ι m ∧
    (∀ ⦃i j : ι⦄, i ≠ j → ∃ r : ℕ, r + 4 = m ∧ ∃ l : Fin r → Cuts ι,
      (∀ k, keep (l k) = true) ∧ (∀ k, i ∈ (l k).val ↔ j ∈ (l k).val) ∧
      Witness (fun k => f (l k))) ∧
    ∃ s : Fin m → Cuts ι, (∀ k, keep (s k) = true) ∧ Witness (fun k => f (s k))

variable [Fintype σ]

omit [Fintype ι] [DecidableEq ι] in
theorem chosen_readings {τ : Type} [Fintype τ] [DecidableEq τ]
    {keep : Cuts ι → Bool} {f : Cuts ι → Reading σ} {p : Data ι}
    {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x)
    (hp : ∀ S, keep S = true → p S = (f S).value x)
    (l : τ → Cuts ι) (hk : ∀ i, keep (l i) = true) (hw : Witness (fun i => f (l i))) :
    AlgebraicIndependent ℚ (fun i => p (l i)) := by
  have he : (fun i => p (l i)) = fun i => (f (l i)).value x :=
    funext fun i => hp (l i) (hk i)
  rw [he]
  exact hw.independent hx

/-- The entire algebraic lower-bound hypothesis used in R11. The chart
identification is required only on kept cuts. -/
theorem rank_to_lower {keep : Cuts ι → Bool} {f : Cuts ι → Reading σ} {p : Data ι}
    {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x)
    (hp : ∀ S, keep S = true → p S = (f S).value x)
    (h : RankTests keep f) : LowerBounds p := by
  obtain ⟨hs,ws,m,hc,hr,s,hk,wk⟩ := h
  refine ⟨chosen_readings hx hp tiny hs ws,m,hc,?_,s,chosen_readings hx hp s hk wk⟩
  intro i j hij
  obtain ⟨r,he,l,hk',ht,wt⟩ := hr hij
  exact ⟨r,he,l,ht,chosen_readings hx hp l hk' wt⟩

#print axioms chosen_readings
#print axioms rank_to_lower
end TinyGeneric
end
