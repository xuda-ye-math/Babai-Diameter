import BabaiDiameter.LogLog.BridgeJointNode

/-! A single nonidentity element has small positive-phase error on every projection. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Joint
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}
variable (p : Road N U v f)

theorem balanced (miss : Miss p) (hit : Hit N U v) (k : ℕ) (hk : k ≤ height N)
    (i : ℕ) : ∃ g, Bound p k i g := by
  induction k generalizing i with
  | zero =>
    let j := if i < 2*N.m then i else 0
    have hj : j < 2*N.m := by
      have := N.positive
      unfold j
      split <;> omega
    obtain ⟨g,ne,move,e⟩ := leaf p miss hit j hj
    refine ⟨g,ne,move,?_⟩
    intro b ib bi hb
    rw [pow_zero] at bi
    have eq : b = j := by unfold j; split <;> omega
    exact eq.symm ▸ e
  | succ k ih =>
    obtain ⟨a,l⟩ := ih (by omega) i
    obtain ⟨c,r⟩ := ih (by omega) (i+2^k)
    exact join p hit hk l r

end Joint

open Joint

theorem joint {G : Type} [Group G] [Fintype G] {d : ℕ}
    {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}
    (p : Road N U v f) (fp : 0 < f)
    (miss : ∀ b, b < 2*N.m → ∃ g : G, g ≠ 1 ∧ ‖U g v-v‖ ≤ N.R^(1/8:ℝ) ∧
      (p.err b g ≤ √f/N.R^90 ∨
        √(hs2 ((U g).toContinuousLinearMap.comp (p.P b)+p.P b)) ≤ √f/N.R^90))
    (hit : ∀ a c : G, a ≠ 1 → c ≠ 1 → ‖U a v-v‖ ≤ N.R → ‖U c v-v‖ ≤ N.R →
      ∃ u, ‖U u v-v‖ ≤ N.R^(0.001:ℝ) ∧ ¬Commute (u*a*u⁻¹) c) :
    ∃ g : G, g ≠ 1 ∧ ‖U g v-v‖ ≤ N.R^(1/7:ℝ) ∧
      ∀ b, b < 2*N.m → p.err b g ≤ √f/N.R^89 := by
  obtain ⟨g,b⟩ := balanced p miss hit (height N) le_rfl 0
  refine ⟨g,b.ne,b.move.trans (displacement_bound N le_rfl),?_⟩
  intro j hj
  have u := b.error j (Nat.zero_le _) (by simpa only [zero_add] using hj.trans_le (covers N)) hj
  exact u.trans (error_bound N fp)

end BabaiDiameter.LogLog.Bridge.Road
