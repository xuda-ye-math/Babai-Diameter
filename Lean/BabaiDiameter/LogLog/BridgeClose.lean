import BabaiDiameter.LogLog.BridgeCloseFinal

/-! A road that fails to separate forces a valid charged or uncharged transition. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix Subgroup Layers Vtlean.NonVN
open scoped Classical

theorem contract {s : Scales} {x : Stage s} (a : Active x) (w : World s) (r : Rates s)
    {cut : Cutoff s.a.A s.P}
    (st : x.Stalled cut s.count) (big : s.bStar ≤ x.base)
    (miss : ∀ b, b < 2*a.N.m → ∃ g : x.f.Q, g ≠ 1 ∧
      ‖a.U g (a.v x.v)-a.v x.v‖ ≤ a.N.R^(1/8:ℝ) ∧
        (a.p.err b g ≤ √x.base/a.N.R^90 ∨
          √(hs2 ((a.U g).toContinuousLinearMap.comp (a.p.P b)+a.p.P b)) ≤ √x.base/a.N.R^90)) :
    r.Resolves w cut x := by
  by_contra deny
  have run (i : ℕ) (hi : i ≤ a.N.m) : a.Runs i := by
    induction i with
    | zero => exact a.start w r st deny miss
    | succ i ih => exact a.advance w r st big deny hi (ih (Nat.le_of_succ_le hi))
  exact a.finish w st (run _ le_rfl)

end BabaiDiameter.LogLog.Bridge.Active
