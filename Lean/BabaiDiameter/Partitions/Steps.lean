import BabaiDiameter.Partitions.Bound

/-! Successive right translations force fixed blocks, admissible rows and centralization. -/
set_option autoImplicit false
namespace BabaiDiameter.Partitions
open Finset
open Real (log log_le_log log_mul log_pow log_nonneg log_le_sub_one_of_pos)
variable {G α β K : Type*} [Group G] {A B : Finset G} {s Y τ U : ℝ}
  {V : BallSystem G} {f : G → α} {P : G → Prop}
open TestingRows Selection Columns Phases Blocks
open scoped commutatorElement
variable {I J : Type*} [Fintype I] [DecidableEq I]
  {M : G → Matrix I I ℂ} {e : I → J} {π : G → Equiv.Perm J}
  {D L : Subgroup G} {χ : J → G → ℂˣ} {T R : Set G} {b : Fin (depth Y) → G}
variable [DecidableEq J] (h : Setting V s Y D M e π χ)
  (w : Common V s Y D χ T R)
variable {x y : G}

include h

theorem fixed (p : x ∈ V.sets s) (q : y ∈ V.sets s) (eq : π x = π y) :
    Fixed V s Y π 10 (x*y⁻¹) := by
  have c := h.chart
  have u := h.toSystem.toAction
  have a : Within V s Y 0 x := by simpa only [Within,pow_zero,mul_one] using p
  have b : Within V s Y 0 y := by simpa only [Within,pow_zero,mul_one] using q
  have m := c.mul a (V.inv b) (by decide : 0 < 10) (by decide)
  have n := c.mono b (by decide : 0 ≤ 90)
  exact ⟨m,by rw [u.mul (c.mono a (by decide)) (V.inv n) (c.mono m (by decide)),
    u.inv n,eq,mul_inv_cancel]⟩

theorem admissible (gen : Layers.Controlled V (s*Y^40) D)
    (p : Fixed V s Y π 10 x) (q : Fixed V s Y π 10 y) (eq : w.action h x = w.action h y) :
    Fixed V s Y π 20 (x*y⁻¹) ∧ Row V s Y D π T (x*y⁻¹) := by
  have u := h.toSystem.toAction
  have r := p.mul u (q.inv u (by decide)) (by decide : 10 < 20) (by decide) (by decide)
  have b := r.mono u (by decide : 20 ≤ 50)
  have e : w.action h (x*y⁻¹) = 1 := by
    apply mul_right_cancel (b:=w.action h y)
    rw [← w.multiply h b (q.mono u (by decide))
      (by rw [inv_mul_cancel_right]; exact p.mono u (by decide)),inv_mul_cancel_right,
      eq,one_mul]
  exact ⟨r,fun a m => ⟨r.mono u (by decide),h.fixedOn (w.small _ m).1 (w.small _ m).2
    (by decide),w.kernel h gen b e m⟩⟩

include w in
theorem central (gen : Layers.Controlled V (s*Y^40) D)
    (p : Fixed V s Y π 20 x ∧ Row V s Y D π T x)
    (q : Fixed V s Y π 20 y ∧ Row V s Y D π T y) (eq : profile χ T x = profile χ T y) :
    Within V s Y 30 (x*y⁻¹) ∧ x*y⁻¹ ∈ Subgroup.centralizer (D : Set G) := by
  have u := h.toSystem.toAction
  have r := p.1.mul u (q.1.inv u (by decide)) (by decide : 20 < 30) (by decide) (by decide)
  refine ⟨r.1,?_⟩
  rw [← w.generates gen,Subgroup.centralizer_closure]
  apply Subgroup.mem_centralizer_iff.mpr
  intro z m
  have l := p.2 z m
  have t := q.2 z m
  have a := r.mono u (by decide : 30 ≤ 80)
  have i : Pair V s Y (axis D) π y⁻¹ z :=
    ⟨t.left.inv u (by decide),t.right,by rw [t.inv_left u]; exact t.swap.mem⟩
  have b : Pair V s Y (axis D) π (x*y⁻¹) z :=
    ⟨a,l.right,by rw [l.mul_left u i]; exact (axis D).mul_mem i.mem l.mem⟩
  symm
  apply (h.toSystem.commute b).mpr
  intro j
  have e : χ j ⁅x,z⁆ = χ j ⁅y,z⁆ := congrFun (congrFun eq j) ⟨z,m⟩
  rw [h.toSystem.difference l t a,e,mul_inv_cancel]

end BabaiDiameter.Partitions
