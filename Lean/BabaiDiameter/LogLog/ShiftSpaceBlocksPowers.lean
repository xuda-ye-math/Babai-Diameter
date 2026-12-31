import BabaiDiameter.LogLog.ShiftSpaceBlocksTransport

/-! All needed powers are short enough to read the block permutation without error. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.BlockShift
open Matrix Blocks Diagonal

variable {I J G : Type} [Group G] [Fintype I] [DecidableEq I]
  {s Y : ℝ} {V : BallSystem G} {A : G → Matrix I I ℂ}
  {e : I → J} {π : G → Equiv.Perm J} {L : Subgroup G}
  {x y : G} {w : J → Phase} {n : ℕ}

theorem power_length (h : Chart V s Y A) (hx : Within V s Y 0 x) (short : (n : ℝ) ≤ Y) :
    Within V s Y 1 (x ^ n) := by
  have a : x ∈ V.sets s := by simpa only [Within, pow_zero, mul_one] using hx
  have b := V.product h.start (List.replicate n x) fun v hv =>
    (List.mem_replicate.mp hv).2.symm ▸ a
  rw [List.prod_replicate, List.length_replicate] at b
  apply V.mono _ b
  rw [pow_one, mul_comm s]
  exact mul_le_mul_of_nonneg_right short h.start

theorem power_perm (h : Action V s Y L A e π) (hx : Within V s Y 0 x) (short : (n : ℝ) ≤ Y) :
    π (x ^ n) = (π x) ^ n := by
  have t := h.toChart
  induction n with
  | zero => rw [pow_zero, h.identity, pow_zero]
  | succ n ih =>
    have le : (n : ℝ) ≤ Y := (Nat.cast_le.mpr (Nat.le_succ n)).trans short
    have b := power_length t hx short
    rw [pow_succ] at b
    rw [pow_succ, h.mul (t.mono (power_length t hx le) (by decide))
      (t.mono hx (by decide)) (t.mono b (by decide)), ih le, pow_succ]

theorem power_transport (h : Action V s Y L A e π)
    (hx : Within V s Y 0 x) (hy : Within V s Y 0 y)
    (a : (A y - diag e w).opNorm ≤ tiny Y 180) (short : (n : ℝ) ≤ Y) :
    Within V s Y 2 ((x ^ n)⁻¹ * y * x ^ n) ∧
    (A ((x ^ n)⁻¹ * y * x ^ n) - diag e (w ∘ ((π x) ^ n : Equiv.Perm J))).opNorm ≤ tiny Y 80 := by
  have b := power_length h.toChart hx short
  rw [← power_perm h hx short]
  exact ⟨conj_length h.toChart b hy, transported h b hy a⟩

variable {M : Type} [AddCommGroup M] {ι : M → G}

theorem signed (h : Chart V s Y A) (zero : ι 0 = 1) (add : ∀ u v, ι (u + v) = ι u * ι v)
    {m : M} (len : Within V s Y 2 (ι m)) (near : (A (ι m) - diag e w).opNorm ≤ tiny Y 80)
    {c : ℤ} (coeff : |c| ≤ 1) :
    Within V s Y 2 (ι (c • m)) ∧
    (A (ι (c • m)) - diag e (c • w)).opNorm ≤ tiny Y 80 := by
  rw [abs_le] at coeff
  rcases (show c = -1 ∨ c = 0 ∨ c = 1 by omega) with rfl | rfl | rfl
  · have neg : ι (-m) = (ι m)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← add, add_neg_cancel, zero])
    rw [neg_one_zsmul, neg_one_zsmul, neg]
    exact ⟨V.inv len, inv h len (by decide) near⟩
  · rw [zero_smul, zero_smul, zero, h.model.identity, diag_zero, sub_self, opNorm_zero]
    exact ⟨h.id _, (positive h.one _).le⟩
  · rw [one_smul, one_smul]
    exact ⟨len, near⟩

end BabaiDiameter.LogLog.BlockShift
