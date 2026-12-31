import BabaiDiameter.LogLog.WindowResetAlphabet

/-! Reset the center by resolvent averaging before adjoining a new pair of letters. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Window
open Matrix Finset Real Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G]

theorem reset [DecidableEq G] {k X : ℝ} (reg : Regime k X) (intX : ∃ N : ℕ, X = N)
    (A : Finset G) (a : Admissible A) (x : G) (a' : Admissible (insert x (insert x⁻¹ A)))
    (v z : G → ℝ) (vn : l2Norm v ≤ 3/2) (zn : l2Norm z ≤ 4/X) {D : ℝ}
    (dp : 1/X ≤ D) (d : X^5 * walkScale k X * stepEnergy (unifOn A ⟨1,a.unit⟩) v ≤ D^2)
    {b B E : ℝ} (lo : X^2 ≤ b) (hi : b ≤ X^8) (room : b+X^2+X^5 ≤ B)
    (floor : exp (-3*X) ≤ E) (top : E ≤ 1/radiusScale k X^4000)
    (base : energy v (referenceLaw reg a) x B z ≤ E) :
    ∃ w : G → ℝ, l2Norm (w-v) ≤ D+4/X ∧
      X^5 * walkScale k X * stepEnergy (unifOn (insert x (insert x⁻¹ A)) ⟨1,a'.unit⟩) w ≤
        (D+10/X)^2 ∧ energy w (referenceLaw reg a') x b 0 ≤ radiusScale k X^410 * E := by
  obtain ⟨N, hN⟩ := intX
  let t : ℕ := N^5
  have ht : (t:ℝ) = X^5 := by rw [hN]; exact Nat.cast_pow _ _
  let σ := unifOn A ⟨1,a.unit⟩
  have sym : SymmetricLaw σ := unif_symmetric a
  let w := smooth σ reg.walkScale_large t (v+z)
  have xp := reg.positive
  have wp := zero_lt_one.trans reg.walkScale_large
  have small : l2Norm w ≤ 2 := by
    have bound : 4/X ≤ 1/2 := (div_le_iff₀ xp).mpr (by linarith only [reg.large])
    exact (smooth_contract σ reg.walkScale_large (v+z) t).trans
      ((l2Norm_add_le _ _).trans (by linarith only [vn, zn, bound]))
  have bp := (sq_nonneg X).trans lo
  have old : energy w (referenceLaw reg a) x (b+X^2) 0 ≤ E := by
    apply (smooth_transfer σ reg.walkScale_large sym (v+z) t x
      (add_nonneg bp (sq_nonneg X)) (ht.symm ▸ room : b+X^2+(t:ℝ) ≤ B)).trans
    have eq : quadratic (v+z) x 0 = quadratic v x z := by
      funext g
      simp only [quadratic, add_zero]
    rw [energy, eq]
    exact base
  have new := prefix_transfer reg A a x a' w small bp hi le_rfl floor old
  obtain ⟨close, mean⟩ := smooth_old_bounds reg σ sym t ht v z zn dp d
  refine ⟨w, close, ?_, new⟩
  have p : 0 ≤ D := (one_div_pos.mpr xp).le.trans dp
  have bound : X^5 * walkScale k X * displacement w x^2 ≤ (1/X)^2 :=
    (mul_le_mul_of_nonneg_left ((displacement_at_one reg a' lo w x).trans new)
      (by positivity : 0 ≤ X^5 * walkScale k X)).trans (letter_cost reg top)
  apply enlarged_energy w (ne := ⟨1, a.unit⟩)
  · exact mean.trans (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) xp.le)) 2)
  · exact bound.trans (pow_le_pow_left₀ (by positivity)
      (dp.trans (le_add_of_nonneg_right (by positivity))) 2)

end BabaiDiameter.LogLog.Window
