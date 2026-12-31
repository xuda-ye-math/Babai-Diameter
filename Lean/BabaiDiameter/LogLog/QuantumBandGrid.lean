import BabaiDiameter.LogLog.QuantumBandDyadic

/-! A grid in the square-root variable makes the strip mass and the
squared spectral gap available at the same threshold. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Band

variable {ι : Type} [Fintype ι] {d L K : ℝ}

def charge (θ h x : ℝ) : ℝ := if θ ≤ √x ∧ √x < θ+h then x else 0

theorem charge_nonneg (θ h : ℝ) {x : ℝ} (xp : 0 ≤ x) : 0 ≤ charge θ h x := by
  unfold charge
  split
  · exact xp
  exact le_rfl

theorem charge_unique {x h u : ℝ} (hp : 0 < h) {i j : ℕ}
    (a : u + i*h ≤ √x ∧ √x < u + i*h + h)
    (b : u + j*h ≤ √x ∧ √x < u + j*h + h) : i = j := by
  have f {i j : ℕ} (ij : i < j) : u + i*h + h ≤ u + j*h := by
    have g : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt ij
    linarith only [mul_le_mul_of_nonneg_right g hp.le]
  rcases lt_trichotomy i j with ij | ij | ij
  · exact False.elim (not_lt_of_ge b.1 (a.2.trans_le (f ij)))
  · exact ij
  exact False.elim (not_lt_of_ge a.1 (b.2.trans_le (f ij)))

theorem charge_sum (m : ℕ) (u : ℝ) {h x : ℝ} (hp : 0 < h) (xp : 0 ≤ x) :
    ∑ j ∈ range m, charge (u+j*h) h x ≤ x := by
  unfold charge
  by_cases e : ∃ j ∈ range m, u+j*h ≤ √x ∧ √x < u+j*h+h
  · obtain ⟨j,hj,ej⟩ := e
    rw [sum_eq_single_of_mem j hj,ite_eq_left ej]
    intro i _ ij
    exact ite_eq_right (fun w => ij (charge_unique hp w ej))
  push Not at e
  rw [sum_eq_zero]
  · exact xp
  intro i hi
  exact ite_eq_right fun w => not_lt_of_ge (e i hi w.1) w.2

theorem grid (a : ι → ℝ) (nn : ∀ i, 0 ≤ a i) (total : ∑ i, a i = 1)
    {v : ℝ} (vp : 0 < v) {m : ℕ} (mp : 0 < m) :
    ∃ θ : ℝ, √v/2 ≤ θ ∧ θ ≤ √v ∧
      (∑ i, charge θ (√v/(4*m)) (a i)) ≤ 1/(m:ℝ) := by
  have pm : 0 < (m:ℝ) := by exact_mod_cast mp
  let h := √v/(4*m)
  have hp : 0 < h := by unfold h; positivity
  let f (j : ℕ) := ∑ i, charge (√v/2+j*h) h (a i)
  obtain ⟨j,hj,best⟩ := (range m).exists_min_image f (nonempty_range_iff.mpr mp.ne')
  refine ⟨√v/2+j*h, le_add_of_nonneg_right (by positivity), ?_, ?_⟩
  · have jm : (j:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le
    have mh : (m:ℝ)*h = √v/4 := by unfold h; field_simp
    linarith only [mul_le_mul_of_nonneg_right jm hp.le,mh,sqrt_nonneg v]
  apply (le_div_iff₀' pm).mpr
  have b := sum_le_sum best
  rw [sum_const,card_range,nsmul_eq_mul] at b
  apply b.trans
  unfold f
  rw [sum_comm,← total]
  exact sum_le_sum fun i _ => charge_sum m _ hp (nn i)

end Band
end BabaiDiameter.LogLog.Quantum
