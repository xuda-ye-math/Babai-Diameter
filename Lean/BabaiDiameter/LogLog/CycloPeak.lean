import BabaiDiameter.LogLog.CycloPeakCost

/-! The peak estimate for the integral projection on a bounded sequence. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Polynomial Finset Cyclo

theorem peak_estimate {E : Type*} [AddCommGroup E] [Module ℂ E] {D n h c : ℕ} {Y δ : ℝ}
    (d2 : 2 ≤ D) (large : 10^10 ≤ Y) (small : (D:ℝ)^1000 ≤ Y) (pos : 0 ≤ δ)
    (hn : 1 ≤ n) (hh : 1 ≤ h) (hle : h ≤ D) (hc : 1 ≤ c) (cle : c ≤ D^(30*h))
    (A : Module.End ℂ E) (v : E →ₗ[ℂ] ℂ) (w : E) (S : Finset ℂ) (size : S.card ≤ D)
    (roots : ∀ z ∈ S, 1 ≤ orderOf z ∧ orderOf z ≤ 2*D^2)
    (P : ℂ[X]) (u : ℂ → E) (decomp : w = ∑ z ∈ S, u z)
    (gen : ∀ z ∈ S, ((A - z • 1)^D) (u z) = 0)
    (peak : ∀ z ∈ S, orderOf z = n → ((A - z • 1)^h) (u z) = 0 ∧
      (X-C z)^h ∣ P - C (c:ℂ) * (X-C z)^(h-1))
    (kill : ∀ z ∈ S, orderOf z ≠ n → (aeval A P) (u z) = 0)
    (bounded : ∀ i : ℕ, (i:ℝ) ≤ Y^6 → ‖v ((A^i) w)‖ ≤ δ) :
    ‖v ((aeval A P) w)‖ ≤ (if h = 1 then (D:ℝ)^34 else (Y^(4*(h-1)))⁻¹) * δ := by
  let d (z : ℂ) := if orderOf z = n then h else D
  have ds (z : ℂ) : 1 ≤ d z ∧ d z ≤ D := by unfold d; split <;> omega
  have nil (z : ℂ) (hz : z ∈ S) : ((A - z • 1)^(d z)) (u z) = 0 := by
    unfold d
    split
    · exact (peak z hz ‹_›).1
    · exact gen z hz
  let Q (z : ℂ) := jordan A v (u z) z (d z)
  have deg (z : ℂ) (_ : z ∈ S) : (Q z).natDegree < D :=
    (block_degree z (ds z).1 _).trans_le (ds z).2
  have seq (i : ℕ) (hi : (i:ℝ) ≤ Y^6) :
      ‖∑ z ∈ S, z^i * (Q z).eval (i:ℂ)‖ ≤ δ := by
    have e : (∑ z ∈ S, z^i * (Q z).eval (i:ℂ)) = v ((A^i) w) := by
      rw [decomp,map_sum,map_sum]
      exact sum_congr rfl fun z hz => jordan_sequence v (roots z hz).1 (nil z hz) i
    rw [e]
    exact bounded i hi
  have cb := coefficient_bound d2 large small pos S size Q deg roots seq
  have yp : 0 < Y := by linarith only [large]
  have cp : (0:ℝ) < c := Nat.cast_pos.mpr hc
  have term (z : ℂ) (hz : z ∈ S) :
      ‖v ((aeval A P) (u z))‖ * Y^(5*(h-1)) ≤ c * (↑(h-1).factorial:ℝ) * (3*δ) := by
    by_cases e : orderOf z = n
    · obtain ⟨nilp,eq⟩ := peak z hz e
      have price := cb z hz (h-1)
      unfold Q d at price
      rw [ite_eq_left e] at price
      rw [peak_norm v (e.symm ▸ hn) hh nilp eq,mul_assoc]
      exact mul_le_mul_of_nonneg_left price (by positivity)
    · rw [kill z hz e,map_zero,norm_zero,zero_mul]
      positivity
  apply peak_conclude d2 large small pos hh hle cle
  rw [decomp,map_sum,map_sum]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  rw [sum_mul]
  apply (sum_le_sum term).trans
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (D:ℝ) * (c * (↑(h-1).factorial:ℝ) * (3*δ)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)
    _ = _ := by ring

end BabaiDiameter.LogLog
