import BabaiDiameter.LogLog.ExcludeSmall

/-! Exclusion of short normal subgroups in a reduced frame.
Commuting with the residual is enough to force triviality. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup Layers
open scoped commutatorElement

namespace Exclude
variable {s : Scales} {e : Estimates} {G I : Type} [Group G] [Finite G]
  [Fintype I] [DecidableEq I] {V : BallSystem G} {M : G → Matrix I I ℂ}

theorem core {D : Subgroup G} [Fintype D] (ctl : Controlled V ((s.P:ℝ)^7) D)
    (full : residual s.B D = D) (cen : Subgroup.centralizer (D:Set G) = ⊥) :
    Core s (V.restrict D) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [subgroupOf_self] using Retention.inside ctl le_rfl
  · apply Subgroup.map_injective D.subtype_injective
    rw [residual_subtype,full,Subgroup.map_top,range_subtype]
  · apply bot_unique
    intro x hx
    have c : x.val ∈ Subgroup.centralizer (D:Set G) := by
      apply mem_centralizer_iff.mpr
      intro y hy
      exact congrArg D.subtype (mem_centralizer_iff.mp hx ⟨y,hy⟩ trivial)
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (cen.le c)))

theorem Data.normal (h : Data s V M) (r : Ready e s) (gen : Controlled V ((s.P:ℝ)^6) ⊤)
    (cen : Subgroup.centralizer (residual s.B (⊤ : Subgroup G) : Set G) = ⊥)
    {J : Subgroup G} [J.Normal]
    (t : (Small s.B J ∧ Controlled V ((s.P:ℝ)^30) J) ∨
      ∀ x ∈ J, x ∈ V.sets ((s.P:ℝ)^30)) : J = ⊥ := by
  let D := residual s.B (⊤ : Subgroup G)
  let : Fintype D := Fintype.ofFinite _
  have ctl : Controlled V ((s.P:ℝ)^7) D := h.residual_short r gen
  have c := core ctl (residual_idem s.B ⊤) cen
  have small : Small s.B J ∧ Controlled V ((s.P:ℝ)^30) J := by
    rcases t with pair|all
    · exact pair
    obtain ⟨_,_,_,_,_,sm⟩ := h.quotient r J (.inr all)
    exact ⟨sm,J,Subgroup.closure_eq J,fun _ hx => all _ hx⟩
  let K : Subgroup G := ⁅D,J⁆
  have sub : K ≤ D := commutator_le_left _ _
  have within : Small s.B (K.subgroupOf D) := by
    apply (small_map D.subtype D.subtype_injective).mp
    rw [map_subgroupOf_eq_of_le sub]
    exact small.1.subgroup (commutator_le_right _ _)
  have cost : Controlled V ((s.P:ℝ)^35) K :=
    h.commutator (gen.mono (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 7))) (by decide) ctl small.2
  have eq := (h.restrict D).small r c within (Retention.inside cost sub)
  have bot : ⁅D,J⁆ = ⊥ := by
    change K = ⊥
    rw [← map_subgroupOf_eq_of_le sub,eq,Subgroup.map_bot]
  exact bot_unique ((le_centralizer_iff.mp
    (commutator_eq_bot_iff_le_centralizer.mp bot)).trans cen.le)

end Exclude

end BabaiDiameter.LogLog
