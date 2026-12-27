import BabaiDiameter.Dimension.Capacity
import BabaiDiameter.Spectral.Cut

/-! Pack the compressions, including the case of a zero projection. -/
set_option autoImplicit false
namespace BabaiDiameter.Squeeze
open Matrix Module Real
open scoped Matrix.Norms.L2Operator
variable {G I : Type*} [Fintype I] [DecidableEq I]
  {P : Matrix I I ℂ} {S : Finset G} {M : G → Matrix I I ℂ}

theorem packing (p : IsStarProjection P) (norm : ∀ x ∈ S, (M x).opNorm ≤ 1)
    (apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/10^50 ≤ (P*M x*P - P*M y*P).opNorm) :
    S.card ≤ 2^(400*P.rank^2) := by
  obtain ⟨W,hW,eq⟩ := p.exists_isometry
  have left := opNorm_le_one_of_isometry hW
  have right : Wᴴ.opNorm ≤ 1 := by rwa [opNorm_conjTranspose]
  let u := fun x => Wᴴ*M x*W
  have small : ∀ x ∈ S, ‖u x‖ ≤ 1 := by
    intro x hx
    rw [← opNorm_eq_norm]
    exact opNorm_mul_le_one (opNorm_mul_le_one right (norm x hx)) left
  have pack := bounded_packing S u (by norm_num : (0:ℝ) < 1/10^51) (m:=200)
    (by norm_num) small (fun x hx y hy ne => by
      rw [← opNorm_eq_norm,← opNorm_isometry_conj hW]
      have le := apart x hx y hy ne
      rw [← eq] at le
      simp only [u,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc] at le ⊢
      exact le.trans' (by norm_num))
  rw [Module.finrank_matrix,Complex.finrank_real_complex,Fintype.card_fin] at pack
  exact pack.trans_eq (by congr 1; ring)

set_option maxRecDepth 4096 in
theorem collision (p : IsStarProjection P) (norm : ∀ x ∈ S, (M x).opNorm ≤ 1)
    (ne : 0 < S.card) {s : ℝ} (rank : (P.rank:ℝ) ≤ 10^100*s^2)
    (large : 10^210*s^4 < log S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (P*M x*P - P*M y*P).opNorm ≤ 1/10^50 := by
  by_contra! no
  have bd := packing p norm (fun x hx y hy h => (no x hx y hy h).le)
  have lg := log_le_log (Nat.cast_pos.mpr ne : 0 < (S.card:ℝ)) (Nat.cast_le.mpr bd)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at lg
  push_cast at lg
  have lr := pow_le_pow_left₀ (Nat.cast_nonneg _) rank 2
  have h2 := mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (sq_nonneg (P.rank:ℝ))
  linarith only [lg,lr,h2,large,show 0 ≤ s^4 by positivity]

end BabaiDiameter.Squeeze
