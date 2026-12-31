import BabaiDiameter.LogLog.BridgeCloseRecover

/-! Room for a temporary list and the entropy of its long word ball. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix Subgroup Layers Vtlean.NonVN
open scoped Classical

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

variable (a : Active x) (w : World s)
include w

theorem allowed_motion {F : Finset x.f.Q} {k : ℕ} (hk : k ≤ a.N.m+1)
    (ok : Allowed x k F) :
    ∀ u ∈ F, ‖a.U u (a.v x.v)-a.v x.v‖ ≤ a.N.R^(0.001:ℝ) := by
  intro u hu
  apply (a.mem_at.mp (ok.short hu)).trans
  apply (Nat.cast_le.mpr hk).trans
  rw [Nat.cast_succ]
  exact (a.room w.large).2.2.2.1

theorem allowed_size {F D : Finset x.f.Q} {k : ℕ} (hk : k ≤ a.N.m+1)
    (ok : Allowed x k F) (size : (D.card:ℝ) ≤ s.W^13) :
    (F.card:ℝ)*D.card ≤ a.N.R^(0.002:ℝ) :=
  (mul_le_mul (ok.size.trans (pow_le_pow_right₀ (by norm_num) hk)) size
    (Nat.cast_nonneg _) (by positivity)).trans (a.room w.large).2.1

omit w in
theorem ceil_room : (⌈a.N.R^30⌉₊:ℝ) ≤ a.N.R^31 := by
  have p := pow_nonneg a.N.Rp.le 30
  have lo := one_le_pow₀ a.N.R1 (n := 30)
  apply (Nat.ceil_lt_add_one p).le.trans
  rw [pow_succ' _ 30]
  exact (add_le_add le_rfl lo).trans (by
    rw [←two_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [a.N.R_large]) p)

omit w in
theorem word_entropy (st : x.Stalled cut s.count) {i : ℕ} (hi : i ≤ a.N.m)
    {F : Finset x.f.Q} (one : 1 ∈ F) {Y : Finset x.f.Q} (sub : Y ⊆ a.p.table i F 1) :
    log ((ball Y ⌈a.N.R^30⌉₊).card:ℝ) ≤ 2*x.base := by
  have fit := (ball_mono_set sub).trans
    (a.words hi one zero_le_one (Nat.cast_nonneg _) a.ceil_room)
  have h : log ((ball Y ⌈a.N.R^30⌉₊).card:ℝ) ≤ x.fLog ((s.R:ℝ)^1200) :=
    log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,one_ball ..⟩))
      (Nat.cast_le.mpr (Finset.card_le_card fit))
  exact h.trans (st.high.trans (mul_le_mul_of_nonneg_right (by norm_num) (baseP st).le))

end BabaiDiameter.LogLog.Bridge.Active
