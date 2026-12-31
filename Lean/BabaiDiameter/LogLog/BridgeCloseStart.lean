import BabaiDiameter.LogLog.BridgeCloseOrbit

/-! The joint witness and its short conjugates start all the centralizer tests. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix Subgroup Layers Vtlean.NonVN
open scoped Classical

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

variable (a : Active x) (w : World s)
include w

theorem keep {F : Finset x.f.Q} (ok : Allowed x (a.N.m+1) F)
    {v : x.f.Q} (small : ‖a.U v (a.v x.v)-a.v x.v‖ ≤ a.N.R^(1/7:ℝ))
    (err : ∀ b, b < 2*a.N.m → a.p.err b v ≤ √x.base/a.N.R^89)
    (g : x.f.Q) (hg : g ∈ ball (x.balls.sets 1) (8*s.W^5)) :
    g*v*g⁻¹ ∈ a.p.table 0 F (4/5) := by
  have len : ‖a.U g (a.v x.v)-a.v x.v‖ ≤ 8*a.N.R^(0.001:ℝ) :=
    (a.mem_at.mp (letters_bound x (mul_nonneg (by norm_num) (pow_nonneg s.Wp.le _)) hg)).trans
      (mul_le_mul_of_nonneg_left (a.room w.large).2.2.1 (by norm_num))
  have room := initial_room a.N
  have top : Road.radius a.N 0 ≤ a.N.R :=
    rpow_le_self_of_one_le a.N.R1 (by norm_num)
  have sh : ‖a.U g (a.v x.v)-a.v x.v‖ ≤ a.N.R := by
    linarith only [len,room,top,norm_nonneg (a.U g (a.v x.v)-a.v x.v),
      rpow_pos_of_pos a.N.Rp (1/7:ℝ)]
  apply a.p.mem_table.mpr
  constructor
  · intro b _ hb
    exact (a.p.err_initial_conj b hb g v sh).trans
      ((add_le_add (err b hb) le_rfl).trans (initial_error _ _))
  · intro u hu
    rw [a.p.start]
    apply (Road.Joint.norm_conj a.U (a.v x.v) u _).trans
    linarith only [room,small,len,a.allowed_motion w le_rfl ok u hu,
      Road.Joint.norm_conj a.U (a.v x.v) g v]

theorem start (r : Rates s) (st : x.Stalled cut s.count) (deny : ¬ r.Resolves w cut x)
    (miss : ∀ b, b < 2*a.N.m → ∃ g : x.f.Q, g ≠ 1 ∧
      ‖a.U g (a.v x.v)-a.v x.v‖ ≤ a.N.R^(1/8:ℝ) ∧
        (a.p.err b g ≤ √x.base/a.N.R^90 ∨
          √(hs2 ((a.U g).toContinuousLinearMap.comp (a.p.P b)+a.p.P b)) ≤ √x.base/a.N.R^90)) :
    a.Runs 0 := by
  obtain ⟨v,nv,small,err⟩ := a.p.joint (baseP st) miss (a.hit w r st deny)
  have hv := a.short_seed (small.trans (rpow_le_self_of_one_le a.N.R1 (by norm_num)))
  have test (y : x.f.Q) (hy : y ∈ ball (x.balls.sets 1) 2) (ny : y ≠ 1) :
      ¬ ∀ g : x.f.Q, Commute (g*v*g⁻¹) y :=
    not_disjoint w r st deny hv (short_six st (starts_two x hy)) nv ny
  intro F ok
  have fit := a.short_table w (Nat.zero_le _) ok.one (show (0:ℝ) ≤ 4/5 by norm_num)
  rcases w.start x.f (x.balls.sets 1) _ (x.table le_rfl)
      ((starts x).trans (short_at st)) (baseP st)
      (a.p.table_one 0 F (by norm_num : (0:ℝ) ≤ 4/5))
      (fun _ h => a.p.table_inv h) (fit.trans (short_at st)) v nv
      (a.keep w ok small err) test with
    done | ⟨h,p,cert,D,adm,keep,lift⟩
  · exact done
  · exact (deny (pay_table w r st p le_rfl p.sub cert adm
      ((quota_start st).trans keep) fit lift)).elim

end BabaiDiameter.LogLog.Bridge.Active
