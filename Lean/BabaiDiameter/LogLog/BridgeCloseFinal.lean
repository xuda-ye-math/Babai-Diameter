import BabaiDiameter.LogLog.BridgeCloseStart

/-! At the final center the error constraints vanish and the transfer is a free contraction. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix Subgroup Layers Vtlean.NonVN
open scoped Classical

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

variable (a : Active x)

def terminal (a : Active x) := a.p.table a.N.m {1} 1

theorem terminal_test (run : a.Runs a.N.m) : Test x a.terminal := by
  have eq : a.terminal = a.p.table a.N.m {1} (4/5) := by
    ext y
    rw [terminal,a.p.mem_table,a.p.mem_table]
    exact ⟨fun h => ⟨fun _ lo hi => (not_lt_of_ge lo hi).elim,h.2⟩,
      fun h => ⟨fun _ lo hi => (not_lt_of_ge lo hi).elim,h.2⟩⟩
  rw [eq]
  exact run _ (Allowed.single x _)

theorem terminal_motion {u : x.f.Q} (hu : u ∈ a.terminal) :
    u ∈ (motionBalls x.f.view.action (a.v.symm (a.p.z a.N.m))).sets
      (Road.radius a.N a.N.m) := by
  rw [mem_motion,←a.motion_eq,a.v.apply_symm_apply]
  have h := (a.p.mem_table.mp hu).2 1 (Finset.mem_singleton_self _)
  simpa only [one_mul,inv_one,mul_one] using h

theorem terminal_drift :
    l2Norm (a.v.symm (a.p.z a.N.m)-x.v) ≤ (s.U:ℝ) := by
  rw [←a.norm,a.v.apply_symm_apply]
  apply (a.p.shift _ le_rfl).trans
  rw [a.R]
  exact (pow_le_pow_right₀ s.R1 (by decide : 1153 ≤ 1201)).trans s.U_covers

theorem finish (w : World s) (st : x.Stalled cut s.count) (run : a.Runs a.N.m) : False := by
  have size : x.base ≤ 2*s.count*log (a.terminal.card:ℝ) :=
    a.recover_size w st le_rfl run (Allowed.single x _)
  have pos : 0 < log (a.terminal.card:ℝ) :=
    pos_of_mul_pos_right ((baseP st).trans_le size) (by positivity)
  have unit : 1 ∈ a.terminal := a.p.table_one _ _ zero_le_one
  have symm : ∀ u ∈ a.terminal, u⁻¹ ∈ a.terminal := fun _ h => a.p.table_inv h
  obtain ⟨g,p,D,adm,keep,words⟩ := Internal.first unit symm pos
    ((a.words_short w le_rfl (Finset.mem_singleton_self _) zero_le_one).trans
      (short_at st)) rfl (a.terminal_test run)
  let z := a.v.symm (a.p.z a.N.m)
  have lift : x.Liftable p.below z (Road.radius a.N a.N.m) D := by
    apply x.passage_lift z p
    intro u hu
    obtain ⟨b,e,hb⟩ := (words u).mp hu
    exact ⟨b,e,a.terminal_motion hb⟩
  have tp := Road.radius_pos a.N a.N.m
  let y := x.transfer p.below z tp adm lift
  apply st.blocked
  refine ⟨y,p.below,(x.transfer_cost p.below z tp adm lift cut).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left a.terminal_drift x.rp.le)),
    .contract ?_ ?_⟩
  · exact x.base_lower.trans (size.trans (mul_le_mul_of_nonneg_left keep (by positivity)))
  · change x.r*Road.radius a.N a.N.m ≤ x.r*(s.R:ℝ)^(1/3-(s.m:ℝ))
    rw [Road.radius,a.m,a.R]

end BabaiDiameter.LogLog.Bridge.Active
