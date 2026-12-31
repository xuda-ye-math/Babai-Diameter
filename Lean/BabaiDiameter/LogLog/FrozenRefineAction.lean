import BabaiDiameter.LogLog.FrozenLifts

/-! The image of conjugation on the abelian subgroup and its right action. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open scoped Classical

variable {G I J C : Type} [Group G] {V : BallSystem G} {Z R j n : ℕ}
  {H B : Subgroup G} {l : G → ℝ}
variable (norm : H ≤ Subgroup.normalizer (B : Set G))
  (τ : FreeGroup (Fin n) →* H)

def conjugation : H →* MulAut B :=
  B.normalizerMonoidHom.comp (Subgroup.inclusion norm)

abbrev actionHom : H →* (conjugation norm).range :=
  (conjugation norm).rangeRestrict

theorem ker_action (x : H) :
    actionHom norm x = 1 ↔ x.val ∈ Subgroup.centralizer (B : Set G) := by
  have e : actionHom norm x = 1 ↔
      Subgroup.inclusion norm x ∈ B.normalizerMonoidHom.ker :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [e,Subgroup.normalizerMonoidHom_ker]
  exact Subgroup.mem_subgroupOf

theorem action_series (h : Layers.term H j ≤ Subgroup.centralizer (B : Set G)) :
    Subgroup.derivedSeries (conjugation norm).range j = ⊥ := by
  have onto := MonoidHom.range_eq_top.mpr (conjugation norm).rangeRestrict_surjective
  rw [← Layers.top,← onto,← Subgroup.map_top (actionHom norm),← Layers.map,Subgroup.map_eq_bot_iff,Layers.top]
  intro x hx
  apply (ker_action norm x).mpr
  apply h
  rw [← Layers.inside]
  exact ⟨x,hx,rfl⟩

def rightAction (φ : MulAut B) : Additive B →+ Additive B :=
  (MulEquiv.toAdditive φ⁻¹).toAddMonoidHom

def induced (u : FreeGroup (Fin n)) : Additive B →+ Additive B :=
  rightAction (conjugation norm (τ u))

theorem induced_mul (x : Additive B) (u v : FreeGroup (Fin n)) :
    induced norm τ (u*v) x = induced norm τ v (induced norm τ u x) := by
  unfold induced
  rw [map_mul,map_mul]
  change Additive.ofMul ((conjugation norm (τ u) * conjugation norm (τ v))⁻¹ x.toMul) = _
  rw [mul_inv_rev]
  rfl

theorem induced_one (x : Additive B) : induced norm τ 1 x = x := by
  unfold induced
  rw [map_one,map_one]
  change Additive.ofMul ((1 : MulAut B)⁻¹ x.toMul) = _
  rw [inv_one]
  rfl

theorem right_value (h : H) (x : Additive B) :
    (rightAction (conjugation norm h) x).toMul.val = h.val⁻¹ * x.toMul.val * h.val := by
  change ((conjugation norm h)⁻¹ x.toMul).val = _
  rw [← map_inv]
  change h.val⁻¹ * x.toMul.val * (h.val⁻¹)⁻¹ = _
  rw [inv_inv]

theorem induced_value (u : FreeGroup (Fin n)) (x : Additive B) :
    (induced norm τ u x).toMul.val = (τ u).val⁻¹ * x.toMul.val * (τ u).val :=
  right_value norm _ _

theorem induced_comm {N : Subgroup (conjugation norm).range} (ab : IsMulCommutative N)
    (image : ((actionHom norm).comp τ).range = N) (u v : FreeGroup (Fin n))
    (x : Additive B) :
    induced norm τ u (induced norm τ v x) = induced norm τ v (induced norm τ u x) := by
  have mem (t) : actionHom norm (τ t) ∈ N := image ▸ ⟨t,rfl⟩
  have e : conjugation norm (τ v) * conjugation norm (τ u) =
      conjugation norm (τ u) * conjugation norm (τ v) :=
    congrArg Subtype.val (setLike_mul_comm (mem v) (mem u))
  rw [← induced_mul,← induced_mul]
  unfold induced
  rw [map_mul,map_mul,map_mul,map_mul,e]

end BabaiDiameter.LogLog.Frozen
