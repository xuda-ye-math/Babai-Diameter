import BabaiDiameter.Layers.Generators
import BabaiDiameter.Foundations.Balls

/-! Generation inside a specified ball and the cost of taking a normal closure. -/
set_option autoImplicit false
namespace BabaiDiameter.Layers
open Subgroup Real
open scoped commutatorElement
variable {G : Type*} [Group G]

def Controlled (B : BallSystem G) (r : ℝ) (W : Subgroup G) : Prop :=
  ∃ A : Set G, closure A = W ∧ A ⊆ (B.sets r : Set G)

variable {B : BallSystem G} {r t s X : ℝ} {W D : Subgroup G}

theorem Controlled.mono (c : Controlled B r W) (h : r ≤ t) : Controlled B t W := by
  obtain ⟨A,ha,sub⟩ := c
  exact ⟨A,ha,sub.trans (Finset.coe_subset.mpr (B.mono h))⟩

theorem Controlled.sup (a : Controlled B r W) (b : Controlled B r D) : Controlled B r (W ⊔ D) := by
  obtain ⟨A,ha,sub⟩ := a
  obtain ⟨T,ht,inc⟩ := b
  exact ⟨A ∪ T,by rw [Subgroup.closure_union,ha,ht],Set.union_subset sub inc⟩

theorem Controlled.bot : Controlled B r ⊥ := ⟨∅,closure_empty,Set.empty_subset _⟩

noncomputable def overhead (s X : ℝ) := 2*((⌈2*X⌉₊:ℝ)*s)

theorem overhead_nn (hs : 0 ≤ s) : 0 ≤ overhead s X := by unfold overhead; positivity

variable [Finite G] {S : Finset G}
structure Generating (B : BallSystem G) (S : Finset G) (s X : ℝ) : Prop where
  size : log (Nat.card G) ≤ X
  pos : 0 ≤ s
  short : S ⊆ B.sets s
  gen : closure (S : Set G) = ⊤

theorem Generating.closure_cost (a : Generating B S s X) (hr : 0 ≤ r)
    {A : Set G} (sub : A ⊆ (B.sets r : Set G)) :
    Controlled B (overhead s X + r) (normalClosure A) := by
  refine ⟨conjugates S A ⌈2*X⌉₊,short_normal_generation a.gen A a.size,?_⟩
  rintro _ ⟨g,hg,x,hx,rfl⟩
  have e := B.words a.pos (Nat.cast_nonneg _) a.short hg
  exact B.conjugate (mul_nonneg (Nat.cast_nonneg _) a.pos) hr e (sub hx)


end BabaiDiameter.Layers
