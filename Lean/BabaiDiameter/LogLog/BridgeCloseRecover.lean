import BabaiDiameter.LogLog.BridgeCloseData

/-! The test lists recover entropy and detect a large conjugacy orbit. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix Subgroup Layers Vtlean.NonVN
open scoped Classical

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

theorem short_hundred (st : x.Stalled cut s.count) :
    x.balls.sets ((s.R:ℝ)^1200) ⊆ x.f.V.sets ((s.P:ℝ)^100) :=
  (short_six st).trans (x.f.V.mono (pow_le_pow_right₀ s.P1 (by decide)))

variable (a : Active x) (w : World s) (st : x.Stalled cut s.count)
include st w

theorem recover_size {i : ℕ} (hi : i ≤ a.N.m) (run : a.Runs i)
    {F : Finset x.f.Q} (ok : Allowed x (a.N.m-i) F) :
    x.base ≤ 2*s.count*log ((a.p.table i F 1).card:ℝ) := by
  apply recover (x.balls.sets 1) _ ⟨1,x.balls.one zero_le_one⟩
    _ (w.chains.2 x.f) (Finset.coe_subset.mpr ((starts_two x).trans (short_hundred st)))
  intro t ht
  have ok' := ok.shift ht
  refine ⟨_,Finset.coe_subset.mpr ((a.short_table w hi ok'.one
      (show (0:ℝ) ≤ 4/5 by norm_num)).trans (short_hundred st)),
    a.p.test_shift (baseP st) hi F t (a.mem_at.mp ht),?_⟩
  intro z hz comm
  exact (run _ ok').detect (short_six st (starts_two x hz)) comm

theorem recover_orbit {i : ℕ} (hi : i ≤ a.N.m) (run : a.Runs i)
    {F : Finset x.f.Q} (ok : Allowed x (a.N.m-i) F) :
    ∃ z ∈ a.p.table i F 1, ∃ Y : Finset x.f.Q, Y ⊆ a.p.table i F 1 ∧ Y.Nonempty ∧
      Set.InjOn (fun u => u⁻¹*z*u) Y ∧
      log ((a.p.table i F 1).card:ℝ) ≤ s.count*log (Y.card:ℝ) := by
  have sub := a.short_two w hi ok.one
  apply recovered_orbit _ (a.p.table_one i F zero_le_one) _ (w.chains.2 x.f)
    (Finset.coe_subset.mpr (sub.trans (short_hundred st)))
  intro z hz comm
  have ok' := ok.shift (x.balls.one zero_le_one)
  apply (run _ ok').detect (short_six st (sub hz))
  intro u hu
  exact comm u (a.p.test_shift (baseP st) hi F 1
    (a.mem_at.mp (x.balls.one zero_le_one)) u hu).1

end BabaiDiameter.LogLog.Bridge.Active
