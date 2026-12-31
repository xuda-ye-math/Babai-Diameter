import BabaiDiameter.LogLog.SocleLift

/-! Short generation at any smaller cutoff. This permits the use of a larger
order parameter for the group of pairs while keeping the original residual. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup Layers
open scoped commutatorElement

theorem Small.cutoff {G : Type*} [Group G] [Finite G] {H : Subgroup G} {B T : ℝ}
    (h : Small B H) (le : B ≤ T) : Small T H := by
  have d := deep_residual T H
  have smaller : Deep B (residual T H) :=
    ⟨d.perfect,fun N n sz => d.large N n (sz.trans le)⟩
  exact bot_unique ((smaller.le (residual_le T H)).trans h.le)

theorem generalized_generation {C : ℝ} {b : ℕ} (degree : Expenses.DegreeBound.{0} C)
    (c : 1 ≤ C) (outer : Passes.OuterIndex.{0} b) :
    ∃ n : ℕ, ∀ {J : Type} [Group J] [Finite J] {V : BallSystem J} {S : Finset J} {s Z : ℝ},
      2 ≤ Z → Generating V S s Z → ∀ B ≤ factorLimit Z,
      Controlled V (s*Z^n) (residual B (⊤ : Subgroup J)) := by
  obtain ⟨m,stage⟩ := SocleLift.reduced degree c outer
  refine ⟨SocleLift.total m,?_⟩
  intro J _ _ V S s Z lo g B cut
  let D := residual B (⊤ : Subgroup J)
  let p := QuotientGroup.mk' D
  have d : ⁅D,D⁆ = D := (deep_residual _ _).perfect
  obtain ⟨R,nR,sol,r⟩ := Socle.radical (J ⧸ D)
  let ψ := QuotientGroup.mk' R
  let φ := ψ.comp p
  have sur : Function.Surjective p := QuotientGroup.mk'_surjective D
  have onto : Function.Surjective φ := (QuotientGroup.mk'_surjective R).comp sur
  have sm := ((residual_quotient (G:=J) B).cutoff cut).onto ψ (QuotientGroup.mk'_surjective R)
  have k : φ.ker = R.comap p := by
    change (QuotientGroup.mk' R).ker.comap p = R.comap p
    rw [QuotientGroup.ker_mk']
  have u : D ≤ φ.ker := by
    rw [k]
    exact (QuotientGroup.ker_mk' D).ge.trans (ker_le_comap p R)
  have h := (stage lo g φ onto r sm).1 D d u
  rw [k] at h
  have hi : 2 ≤ log (Z^4) := by
    rw [log_pow]
    push_cast
    linarith only [Vtlean.NonVN.half_le_log_two.trans (log_le_log (by norm_num) lo)]
  have one : 1 ≤ Z := by linarith only [lo]
  have gx : Generating V S s (Z^4) :=
    ⟨g.size.trans (le_self_pow₀ one (by decide)),g.pos,g.short,g.gen⟩
  have sn := g.pos
  obtain ⟨N,_,u,v,ctl⟩ := InnerKernel.soluble gx (InnerKernel.size_quotient sur gx.size)
    (one_le_pow₀ one) hi d h (by positivity)
  have eq : N = D := le_antisymm (v.trans (QuotientGroup.ker_mk' D).le) u
  rw [eq] at ctl
  exact ctl.mono (SocleLift.cost lo sn m)

end BabaiDiameter.LogLog
