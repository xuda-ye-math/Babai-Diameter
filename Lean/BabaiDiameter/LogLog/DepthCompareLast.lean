import BabaiDiameter.LogLog.DepthCompareGraph

/-! Short commutators of column-kernel generators lie in the center of the captured layer. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Depth
open Subgroup Vtlean.NonVN Blocks Phases Real
open scoped commutatorElement

namespace Comparison
variable {U : Type} [Group U] {x y c : U}

theorem shift (hx : Commute x ⁅x,c⁆) : x⁻¹*c*x = ⁅x,c⁆⁻¹*c := by
  calc
    _ = x⁻¹*⁅x,c⁆⁻¹*x*c := by rw [commutatorElement_def]; group
    _ = _ := by rw [hx.inv_left.inv_right.eq]; group

theorem double_shift (hx : Commute x ⁅x,c⁆) (hy : Commute y ⁅y,c⁆)
    (cross : Commute y ⁅x,c⁆) :
    y⁻¹*(x⁻¹*c*x)*y = ⁅x,c⁆⁻¹*⁅y,c⁆⁻¹*c := by
  rw [shift hx, ← mul_assoc y⁻¹, cross.inv_left.inv_right.eq]
  simp only [mul_assoc, ← shift hy]

theorem pair_commutes (hx : Commute x ⁅x,c⁆) (hy : Commute y ⁅y,c⁆)
    (xy : Commute x ⁅y,c⁆) (yx : Commute y ⁅x,c⁆)
    (cc : Commute ⁅x,c⁆ ⁅y,c⁆) : c*⁅x,y⁆ = ⁅x,y⁆*c := by
  calc
    _ = x*y*(y⁻¹*(x⁻¹*c*x)*y)*x⁻¹*y⁻¹ := by rw [commutatorElement_def]; group
    _ = ⁅x,y⁆*c := by
      rw [double_shift hx hy yx,cc.inv_left.inv_right.eq,← double_shift hy hx xy,
        commutatorElement_def]
      group

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [DecidableEq J]
  {s : Scales} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {D : Subgroup G} {e : I → J} {σ : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {T R : Set G}

theorem last [D.Normal] (h : Columns.Setting V 1 s.P D M e σ χ)
    (w : Columns.Common V 1 s.P D χ T R)
    (ctl : Layers.Controlled V (1*(s.P:ℝ)^40) D)
    (cap : ∀ x, Within V 1 s.P 30 x → x ∈ centralizer (D : Set G) → x ∈ D)
    (A : Set G) (fixed : ∀ x ∈ A, Fixed V 1 s.P σ 20 x ∧ w.action h x = 1) :
    Layers.term (closure A) 2 = ⊥ := by
  have act := h.toSystem.toAction
  have pair : ⁅closure A,closure A⁆ ≤ Columns.axis D := by
    apply Layers.test
    intro x hx y hy
    obtain ⟨fx,ax⟩ := fixed x hx
    obtain ⟨fy,ay⟩ := fixed y hy
    have u := fx.mono act (by decide : 20 ≤ 50)
    have v := fy.mono act (by decide : 20 ≤ 50)
    have cent : ⁅x,y⁆ ∈ centralizer (D : Set G) := by
      rw [← w.generates ctl,centralizer_closure]
      apply mem_centralizer_iff.mpr
      intro c hc
      exact pair_commutes (w.kernel_comm h ctl u ax hc u) (w.kernel_comm h ctl v ay hc v)
        (w.kernel_comm h ctl v ay hc u) (w.kernel_comm h ctl u ax hc v)
        (Columns.axis_comm (w.kernel h ctl u ax hc) (w.kernel h ctl v ay hc))
    exact ⟨cap _ (h.chart.bracket fx.1 fy.1 (by decide) (by decide)) cent,cent⟩
  change ⁅⁅closure A,closure A⁆,⁅closure A,closure A⁆⁆ = ⊥
  apply commutator_eq_bot_iff_le_centralizer.mpr
  intro x hx
  exact mem_centralizer_iff.mpr fun y hy => Columns.axis_comm (pair hy) (pair hx)

end Comparison
end BabaiDiameter.LogLog.Depth
