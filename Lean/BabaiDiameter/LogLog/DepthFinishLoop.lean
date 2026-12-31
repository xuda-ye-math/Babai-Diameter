import BabaiDiameter.LogLog.DepthFinishLoss
import BabaiDiameter.LogLog.DepthReturn

/-! The alphabet of each round consists of differences from a subset of
the original table. All its word balls therefore satisfy the same bound. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth.Finish
open Real Subgroup Vtlean.NonVN
open scoped Classical
variable {s : Scales} {b : ℝ}

theorem loop (w : World s) (f : Frame s) (fp : 1 ≤ b) (size : log b ≤ s.W)
    (B : Finset f.Q) (ne : B.Nonempty) (mass : b/s.W^5 ≤ log (B.card:ℝ))
    (short : ∀ x ∈ diff B, x ∈ f.V.sets ((s.P:ℝ)^6))
    (growth : ∀ L : ℝ, 1 ≤ L →
      log ((ball (diff B) L).card:ℝ) ≤ b*((s.R:ℝ)^1200*L)^(1/s.ℓ))
    {k : ℕ} (C : Finset f.Q) (cb : C ⊆ B) (cn : C.Nonempty)
    (hi : (k:ℝ) ≤ 10^13*log b) (cost : (4:ℝ)^k ≤ s.P)
    (done : Layers.term (closure (diff C:Set f.Q)) k = ⊥)
    (used : log (B.card:ℝ) - log (C.card:ℝ) + k*(3/(log s.P)^9*log (B.card:ℝ)) ≤
      (1/(log s.P)^6)*log (B.card:ℝ)) :
    ∃ E : Finset f.Q, E ⊆ B ∧ E.Nonempty ∧
      (1-1/(log s.P)^6)*log (B.card:ℝ) ≤ log (E.card:ℝ) ∧
      Layers.term (closure (diff E:Set f.Q)) ⌈10^60*s.ℓ⌉₊ = ⊥ := by
  have nn : 0 ≤ log (B.card:ℝ) := log_nonneg (Nat.one_le_cast.mpr (Finset.card_pos.mpr ne))
  induction k using Nat.strong_induction_on generalizing C with
  | ind k ih =>
    obtain ⟨live,room⟩ := available nn mass used
    by_cases finish : k ≤ ⌈10^60*s.ℓ⌉₊
    · exact ⟨C,cb,cn,live,bot_unique ((Layers.decreasing _ finish).trans done.le)⟩
    have lo : 10^60*s.ℓ ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_ge finish))
    have sub := diff_mono cb
    have words (L : ℝ) (le : 1 ≤ L) :
        log ((ball (diff C) L).card:ℝ) ≤ b*((s.R:ℝ)^1200*L)^(1/s.ℓ) := by
      apply le_trans _ (growth L le)
      exact log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,Vtlean.NonVN.one_ball _ _⟩))
        (Nat.cast_le.mpr (Finset.card_le_card (ball_mono_set sub)))
    obtain ⟨D,dc,dn,step,j,jk,stop⟩ :=
      reduce w f fp size C cn room (fun x hx => short x (sub hx)) words hi lo cost done
    have upper := log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr cn))
      (Nat.cast_le.mpr (Finset.card_le_card cb))
    exact ih j jk D (dc.trans cb) dn ((Nat.cast_le.mpr jk.le).trans hi)
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) jk.le).trans cost) stop
      (update jk nn upper used step)

end BabaiDiameter.LogLog.Depth.Finish
