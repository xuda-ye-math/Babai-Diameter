import BabaiDiameter.LogLog.CycloSamples

/-! Extraction of the coefficients of a short sum of polynomially weighted frequencies. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Polynomial Real

theorem coefficient_bound {D : ℕ} {Y δ : ℝ}
    (d2 : 2 ≤ D) (large : 10^10 ≤ Y) (small : (D:ℝ)^1000 ≤ Y) (pos : 0 ≤ δ)
    (S : Finset ℂ) (size : S.card ≤ D) (P : ℂ → ℂ[X]) (deg : ∀ z ∈ S, (P z).natDegree < D)
    (roots : ∀ z ∈ S, 1 ≤ orderOf z ∧ orderOf z ≤ 2*D^2)
    (bounded : ∀ i : ℕ, (i:ℝ) ≤ Y^6 → ‖∑ z ∈ S, z^i * (P z).eval (i:ℂ)‖ ≤ δ)
    (z : ℂ) (hz : z ∈ S) (k : ℕ) : ‖(P z).coeff k‖ * Y^(5*k) ≤ 3*δ := by
  obtain ⟨nB,bH,L,lp,spread,room⟩ := Cyclo.parameters d2 large small
  have bound := Cyclo.sample_estimate d2 nB bH lp spread room ⟨z,hz⟩ size deg roots bounded
  have bp : 0 ≤ Y^5 := (Nat.cast_nonneg _).trans nB
  have hp : ((0:ℕ):ℝ) ≤ Y^6 := by rw [Nat.cast_zero]; exact bp.trans bH
  rw [pow_mul]
  apply Cyclo.coefficient_disk (P z) (deg z hz) bp
  intro t ht
  have step := Cyclo.sample_variation (by omega : 1 ≤ D) _ (deg z hz) lp spread room
    (bound z hz) hp (t:=t) (by simpa using ht)
  have dz : (1:ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have diff := (le_mul_of_one_le_left (norm_nonneg _) dz).trans step
  have tr := norm_sub_le ((P z).eval t - (P z).eval ((0:ℕ):ℂ)) (- (P z).eval ((0:ℕ):ℂ))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at tr
  exact tr.trans ((add_le_add diff (bound z hz 0 hp)).trans (by linarith only [pos]))

end BabaiDiameter.LogLog
