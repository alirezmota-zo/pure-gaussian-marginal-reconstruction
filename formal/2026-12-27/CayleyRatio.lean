import CayleyFinCycle
import CayleyActualPrincipal

namespace TinyGaussian
open Matrix Finset
noncomputable section

def principalCayley {I:Type*} [DecidableEq I] [Fintype I]
    (M:Matrix I I ℝ) (s:Finset I) : ℝ :=
  (((2:ℝ) • M⁻¹ - 1).submatrix (Subtype.val:s→I) (Subtype.val:s→I)).det

theorem cycle_projector_sub {n:ℕ} (s:Finset (Fin n)) (t:ℝ) :
    cycleLoaded (fun _ : Fin n => 1) t -
      (2:ℝ) • diagonal (fun i => if i∈s then (1:ℝ) else 0) =
    cycleLoaded (fun i => if i∈s then -1 else 1) t := by
  ext i j
  by_cases h:i=j
  · subst j
    by_cases hi:i∈s <;> norm_num [cycleLoaded, hi]
  · simp [cycleLoaded,h]

theorem flip_sub_projector {I:Type*} [Fintype I] [DecidableEq I]
    (M:Matrix I I ℝ) (a b:I) (hab:a≠b) (s:Finset I) :
    flipEdge M a b - (2:ℝ) • diagonal (fun i=>if i∈s then (1:ℝ) else 0) =
      flipEdge (M-(2:ℝ) • diagonal (fun i=>if i∈s then (1:ℝ) else 0)) a b := by
  ext i j
  by_cases h:i=j
  · subst j
    have hh : ¬((i=a ∧ i=b) ∨ (i=b ∧ i=a)) := by
      rintro (⟨ha,hb⟩|⟨hb,ha⟩) <;> exact hab (ha.symm.trans hb)
    simp [flipEdge,hh]
  · simp [flipEdge,h]

/-- Actual principal Cayley signed-cycle determinant contrast, including
the numerator cancellation and exact denominator product, no asymptotic input. -/
theorem actual_cayley_ratio {n:ℕ} (hn:3≤n) (he:Even n) (t:ℝ)
    (a:Fin n) (s:Finset (Fin n))
    (hp:IsUnit (cycleLoaded (fun _ : Fin n => 1) t).det)
    (hm:IsUnit (flipEdge (cycleLoaded (fun _ : Fin n => 1) t) a (finRotate n a)).det) :
    let M := cycleLoaded (fun _ : Fin n => 1) t
    let N := flipEdge M a (finRotate n a)
    let A := flipEdge (cycleLoaded (fun i=>if i∈s then -1 else 1) t) a (finRotate n a)
    principalCayley M s-principalCayley N s =
      (-1:ℝ)^s.card*(-4*t^n)*(N.det-A.det)/(M.det*N.det) := by
  dsimp only
  let M := cycleLoaded (fun _ : Fin n => 1) t
  let N := flipEdge M a (finRotate n a)
  let B := cycleLoaded (fun i=>if i∈s then -1 else 1) t
  let A := flipEdge B a (finRotate n a)
  let r := (-1:ℝ)^s.card
  have hrsq : r*r=1 := by
    dsimp [r]
    rw [←mul_pow]
    norm_num
  have hpos := cayley_actual_principal_det M s hp
  have hneg := cayley_actual_principal_det N s hm
  have hM : M-(2:ℝ) • diagonal (fun i=>if i∈s then (1:ℝ) else 0)=B :=
    cycle_projector_sub s t
  have hN : N-(2:ℝ) • diagonal (fun i=>if i∈s then (1:ℝ) else 0)=A := by
    dsimp [N,A]
    rw [flip_sub_projector _ _ _ (Ne.symm (rotate_fixed_free (show 2≤n by omega) a)),hM]
  rw [hM] at hpos
  rw [hN] at hneg
  change r*principalCayley M s*M.det=B.det at hpos
  change r*principalCayley N s*N.det=A.det at hneg
  have hp' : principalCayley M s*M.det=r*B.det := by
    rw [←hpos]
    calc
      _ = (r*r)*(principalCayley M s*M.det) := by rw [hrsq,one_mul]
      _ = _ := by ring
  have hm' : principalCayley N s*N.det=r*A.det := by
    rw [←hneg]
    calc
      _ = (r*r)*(principalCayley N s*N.det) := by rw [hrsq,one_mul]
      _ = _ := by ring
  have hd : N.det-M.det=4*t^n := cycle_loaded_contrast hn he _ t a
  have ha : A.det-B.det=4*t^n := cycle_loaded_contrast hn he _ t a
  change principalCayley M s-principalCayley N s =
    r*(-4*t^n)*(N.det-A.det)/(M.det*N.det)
  apply (eq_div_iff (mul_ne_zero hp.ne_zero hm.ne_zero)).mpr
  calc
    _ = (principalCayley M s*M.det)*N.det -
        (principalCayley N s*N.det)*M.det := by ring
    _ = r*(-4*t^n)*(N.det-A.det) := by
      rw [hp',hm',show B.det=A.det-4*t^n by linarith,
        show M.det=N.det-4*t^n by linarith]
      ring

#print axioms actual_cayley_ratio
end
end TinyGaussian
