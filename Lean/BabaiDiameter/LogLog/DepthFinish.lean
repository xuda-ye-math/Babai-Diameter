import BabaiDiameter.LogLog.DepthFinishLoop

/-! A large subtable whose differences generate a group of bounded
derived length. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real Subgroup Vtlean.NonVN
open scoped Classical

theorem table_depth {s : Scales} (w : World s) (f : Frame s) (V : BallSystem f.Q)
    (big : s.bStar ≤ log ((V.sets 1).card:ℝ))
    (growth : ∀ t : ℝ, (s.R:ℝ)^1200 ≤ t →
      log ((V.sets t).card:ℝ) ≤ log ((V.sets 1).card:ℝ)*t^(1/s.ℓ))
    (B : Finset f.Q) (ne : B.Nonempty)
    (mass : log ((V.sets 1).card:ℝ)/s.W^5 ≤ log (B.card:ℝ))
    (sub : diff B ⊆ V.sets ((s.R:ℝ)^1170))
    (short : ∀ x ∈ diff B, x ∈ f.V.sets ((s.P:ℝ)^6))
    (sol : Group.IsSolvable (Subgroup.closure (diff B:Set f.Q))) :
    ∃ E : Finset f.Q, E ⊆ B ∧ E.Nonempty ∧
      (1-1/(log s.P)^6)*log (B.card:ℝ) ≤ log (E.card:ℝ) ∧
      Layers.term (Subgroup.closure (diff E:Set f.Q)) ⌈10^60*s.ℓ⌉₊ = ⊥ := by
  let b := log ((V.sets 1).card:ℝ)
  have fp : 1 ≤ b := le_trans (by norm_num) (Initial.size w.large big).1
  have size : log b ≤ s.W := by
    have vol : b ≤ s.a.Y := by
      apply le_trans _ (f.volume.trans s.XY)
      apply log_le_log (Nat.cast_pos.mpr (V.positive zero_le_one))
      rw [Nat.card_eq_fintype_card]
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
    apply (log_le_log (zero_lt_one.trans_le fp) vol).trans
    rw [s.logY]
    exact mul_le_of_le_one_right s.Wp.le (by linarith only [log_two_lt_d9])
  have words (L : ℝ) (le : 1 ≤ L) :
      log ((ball (diff B) L).card:ℝ) ≤ b*((s.R:ℝ)^1200*L)^(1/s.ℓ) := by
    have hi := sub.trans (V.mono (pow_le_pow_right₀ s.R1 (by decide : 1170 ≤ 1200)))
    have h := V.words (by positivity) (zero_le_one.trans le) hi
    rw [mul_comm L] at h
    apply le_trans _ (growth _ (le_mul_of_one_le_right (by positivity) le))
    exact log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,Vtlean.NonVN.one_ball _ _⟩))
      (Nat.cast_le.mpr (Finset.card_le_card h))
  obtain ⟨k,hi,cost,done⟩ := initial w.large f V big growth (diff B) sub sol
  have nn := log_nonneg (Nat.one_le_cast (α := ℝ) |>.mpr (Finset.card_pos.mpr ne))
  exact Finish.loop w f fp size B ne mass short words B (Finset.Subset.refl _) ne
    hi cost done (Finish.initial_loss cost nn)

end BabaiDiameter.LogLog.Depth
