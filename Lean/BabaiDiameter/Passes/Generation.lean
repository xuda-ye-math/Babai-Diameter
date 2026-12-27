import BabaiDiameter.Passes.Polynomial

/-! Polynomial length generators of the full base of any finite semisimple action. -/
set_option autoImplicit false
namespace BabaiDiameter.Passes
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}
universe u

def Generation (X R : ℝ) : Prop :=
  ∀ {L : Type u} [Group L] [Finite L] {F : BallSystem L} {A : Finset L} {s : ℝ}
    {I : Type u} {T : I → Type u} [∀ i, Group (T i)] [Finite I] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] {q : L →* MulAut (∀ i, T i)},
    (∀ i, ¬ IsMulCommutative (T i)) → inn (∀ i, T i) ≤ q.range →
    log (Nat.card (∀ i, T i)) ≤ X → Generating F A s X →
    closure ((Coordinates.base F q).sets (R*s) : Set (∀ i, T i)) = ⊤

theorem Generation.mono (h : Generation.{u} X R) (l : R ≤ Y) : Generation.{u} X Y := by
  intro L _ _ F A s I T _ _ _ _ q na u sz g
  apply top_unique
  exact (h na u sz g).ge.trans (Subgroup.closure_mono (Finset.coe_subset.mpr
    ((Coordinates.base F q).mono (mul_le_mul_of_nonneg_right l g.pos))))

theorem polynomial {C : ℝ} {b : ℕ} (degree : Expenses.DegreeBound.{u} C)
    (c : 1 ≤ C) (outer : OuterIndex.{u} b) :
    ∃ n : ℕ, ∀ {k X : ℝ}, Regime k X → Generation.{u} X (X^n) := by
  obtain ⟨a,h⟩ := uniform degree c outer
  obtain ⟨n,u⟩ := Poly.base a
  refine ⟨n,fun {k X} r => ?_⟩
  refine Generation.mono ?_ (u X r.large).2
  intro L _ _ F A s I T _ _ _ _ q na t sz g
  exact generate r (h X (by linarith only [r.large])) na t sz g

end BabaiDiameter.Passes
