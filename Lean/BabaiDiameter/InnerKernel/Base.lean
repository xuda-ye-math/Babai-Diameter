import BabaiDiameter.InnerKernel.Residual
import BabaiDiameter.InnerKernel.Kill

/-! Generating a nonabelian semisimple base by short lifts. -/
set_option autoImplicit false
namespace BabaiDiameter.InnerKernel
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}
variable {T : ι → Type*} [∀ i, Group (T i)] {i j k : ι}
  {q : G →* MulAut (∀ i, T i)} {u v : ∀ i, T i} {f g : MulAut (∀ i, T i)}
open FactorAction Retention
variable {δ : G →* MulAut H}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]

universe u
variable {R Z : ℝ}

theorem base (na : ∀ i, ¬ IsMulCommutative (T i))
    (h : OnSubgroups.{u} X Y R) {L : Type u} [Group L] [Finite L]
    {F : BallSystem L} {A : Finset L} {α : L →* MulAut (∀ i, T i)}
    (inner_le : inn (∀ i, T i) ≤ α.range) (g : Generating F A s X)
    (big : 1 ≤ X) (sz : (Nat.card ι:ℝ) ≤ 2*X) (size : (Nat.card ι:ℝ) ≤ Y)
    (e : 6*X ≤ R) (a : 6*X ≤ Z) (outer : ∀ i, 3*((inn (T i)).index:ℝ) ≤ Z) :
    closure ((Coordinates.base F α).sets (price X R Z*s) : Set (∀ i, T i)) = ⊤ := by
  have := Sections.product_perfect na
  obtain ⟨P,n,p,l,m⟩ := residual inner_le
  obtain ⟨B,_,u,b,k⟩ := reduction na h g p l big sz size e a outer
  exact generate (Coordinates.center na) b (m.trans (map_mono u)) k

end BabaiDiameter.InnerKernel
