import BabaiDiameter.Posterior.Observation

/-! Point prediction given the restriction of a permutation to a finite sample. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing

def prediction {G I : Type} [Group G] (p : G →* Equiv.Perm I) (μ : Law G)
    (S : Finset I) (x : G) (i j : I) : ℝ :=
  (μ.cond (fun y => ∀ a ∈ S, p y a = p x a)).pr (fun y => p y i = j)

end BabaiDiameter.LogLog.Packing
