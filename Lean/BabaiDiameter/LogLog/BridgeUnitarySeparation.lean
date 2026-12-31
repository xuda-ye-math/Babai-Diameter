import BabaiDiameter.LogLog.BridgeUnitaryDimension

/-! Transfer the separating road projection to complex coordinates without losing the rank bound. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Active
open Real Matrix
open scoped Classical ComplexOrder

namespace Compression
variable {s : Scales} {x : Stage s}

theorem chosen (a : Active x) (sep : ¬(∀ b, b < 2*a.N.m → ∃ g : x.f.Q, g ≠ 1 ∧
      ‖a.U g (a.v x.v)-a.v x.v‖ ≤ a.N.R^(1/8:ℝ) ∧
        (a.p.err b g ≤ √x.base/a.N.R^90 ∨
          √(hs2 ((a.U g).toContinuousLinearMap.comp (a.p.P b)+a.p.P b)) ≤ √x.base/a.N.R^90))) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (U : x.f.Q →* Matrix J J ℂ) (Q : Matrix J J ℂ),
      (∀ g, U g ∈ unitaryGroup J ℂ) ∧ IsStarProjection Q ∧
      (Q.rank:ℝ)*s.J ≤ exp 600*x.base ∧
      (∀ g ∈ x.balls.sets (s.R:ℝ), (Q*U g-U g*Q).frobeniusNorm ≤ √x.base/(s.R:ℝ)^250) ∧
      (∀ g ∈ x.balls.sets ((s.R:ℝ)^(1/8:ℝ)), g ≠ 1 → ∀ ζ : ℂ, ‖ζ‖=1 →
        √x.base/(s.R:ℝ)^90 < (U g*Q-ζ • Q).frobeniusNorm) := by
  obtain ⟨b,bad⟩ := not_forall.mp sep
  obtain ⟨hb,fail⟩ := Classical.not_imp.mp bad
  obtain ⟨idp,sa,rank⟩ := a.p.proj b hb
  obtain ⟨U,Q,unit,proj,dim,comm,phase⟩ := complexify a.U (a.p.P b) idp sa
  refine ⟨Fin (Fintype.card x.f.I),inferInstance,inferInstance,U,Q,unit,proj,?_,?_,?_⟩
  · rw [dim]
    rw [a.R] at rank
    exact rank.trans (mul_le_mul_of_nonneg_left a.small (exp_pos _).le)
  · intro g hg
    rw [comm,←a.R]
    apply a.p.comm 0 b (Nat.zero_le b) hb
    rw [a.p.start,a.motion_eq,a.R]
    exact mem_motion.mp hg
  · intro g hg ng ζ u
    have motion : ‖a.U g (a.v x.v)-a.v x.v‖ ≤ a.N.R^(1/8:ℝ) := by
      rw [a.motion_eq,a.R]
      exact mem_motion.mp hg
    rw [←a.R]
    by_contra! low
    exact fail ⟨g,ng,motion,min_le_iff.mp ((phase g ζ u).trans low)⟩

end Compression

end BabaiDiameter.LogLog.Bridge.Active
