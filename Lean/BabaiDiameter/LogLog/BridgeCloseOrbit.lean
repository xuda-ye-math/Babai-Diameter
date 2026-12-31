import BabaiDiameter.LogLog.BridgeCloseAdvance

/-! Under failure of a paid descent, short conjugation separates any two short seeds. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix Subgroup Layers Vtlean.NonVN
open scoped Classical

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

variable (a : Active x)

theorem short_seed {g : x.f.Q} (hg : ‖a.U g (a.v x.v)-a.v x.v‖ ≤ a.N.R) :
    g ∈ x.balls.sets ((s.R:ℝ)^1200) := by
  rw [a.mem_at,←a.R]
  exact hg.trans (le_self_pow₀ a.N.R1 (by decide))

theorem hit (w : World s) (r : Rates s) (st : x.Stalled cut s.count)
    (deny : ¬ r.Resolves w cut x) (g y : x.f.Q) (ng : g ≠ 1) (ny : y ≠ 1)
    (hg : ‖a.U g (a.v x.v)-a.v x.v‖ ≤ a.N.R)
    (hy : ‖a.U y (a.v x.v)-a.v x.v‖ ≤ a.N.R) :
    ∃ u, ‖a.U u (a.v x.v)-a.v x.v‖ ≤ a.N.R^(0.001:ℝ) ∧ ¬Commute (u*g*u⁻¹) y := by
  have gs := a.short_seed hg
  have ys := short_six st (a.short_seed hy)
  have sub := (short_six st).trans (x.f.V.mono (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 60)))
  obtain ⟨F,fit,_,det⟩ :=
    w.orbits x.f (x.balls.sets 1) g ((starts x).trans sub) (sub gs)
  have cp : (s.count:ℝ) ≤ a.N.R^(0.001:ℝ) :=
    w.count_small.trans ((pow_le_pow_right₀ s.W1 (by decide : 2 ≤ 5)).trans
      (a.room w.large).2.2.1)
  by_contra! none
  apply not_disjoint w r st deny gs ys ng ny
  intro u
  have all (t : x.f.Q) (ht : t ∈ F) : Commute y (t*g*t⁻¹) := by
    have bound := a.mem_at.mp (letters_bound x (Nat.cast_nonneg _) (fit ht))
    exact (none t (bound.trans cp)).symm
  exact (det y (sub (a.short_seed hy)) all u
    (by rw [(x.table (le_refl 1)).generates]; trivial)).symm

theorem initial_room (N : Scale) :
    N.R^(1/7:ℝ) + 18*N.R^(0.001:ℝ) ≤ Road.radius N 0 := by
  have h : 19 ≤ N.R^(0.001:ℝ) := by
    rw [rpow_def_of_pos N.Rp]
    exact (show 19 ≤ log N.R*0.001+1 by linarith only [N.log_large]).trans (add_one_le_exp _)
  have g : N.R^(0.001:ℝ) ≤ N.R^(1/7:ℝ) :=
    rpow_le_rpow_of_exponent_le N.R1 (by norm_num)
  apply (show _ ≤ 19*N.R^(1/7:ℝ) by linarith only [g]).trans
  apply (mul_le_mul_of_nonneg_right h (rpow_nonneg N.Rp.le _)).trans
  rw [←rpow_add N.Rp,Road.radius,Nat.cast_zero]
  exact rpow_le_rpow_of_exponent_le N.R1 (by norm_num)

theorem initial_error (N : Scale) (f : ℝ) :
    √f/N.R^89 + 2*(√f/N.R^250) ≤ 4/5*Road.tol N f 0 := by
  have h : 10 ≤ N.R := by linarith only [N.R_large]
  have b := N.room_gain (by decide : 87+1 ≤ 89) h (sqrt_nonneg f)
  have c := N.room_gain (by decide : 87+1 ≤ 250) h (sqrt_nonneg f)
  rw [Road.tol,pow_zero,one_mul]
  linarith only [b,c,div_nonneg (sqrt_nonneg f) (pow_nonneg N.Rp.le 87)]

end BabaiDiameter.LogLog.Bridge.Active
