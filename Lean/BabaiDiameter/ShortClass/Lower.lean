import BabaiDiameter.ShortClass.Slow
import BabaiDiameter.ShortClass.Fiber
import BabaiDiameter.Recording.TinySet
import BabaiDiameter.Amplify.Middle

/-! A failure of the class bound produces a large short centralizer of an element with a large class. -/
set_option autoImplicit false
namespace BabaiDiameter.ShortClass
open Module Real Finset
open scoped commutatorElement

open Natural OrbitSize Mixing Amplify
variable {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype G] [Fintype K] [IsSimpleGroup G]
  {p : H →* G} {ρ : H →* (V ≃ₗ[K] V)} (a : DenseCover p ρ)
  (na : ¬ IsMulCommutative G) {B : BallSystem G}
  (gen : Subgroup.closure (B.sets 1 : Set G) = ⊤)
include a na gen

theorem low_support {X : ℝ} (size : log (Fintype.card G) ≤ X) (high : 10^10 ≤ log X)
    (big : 100 ≤ volume B 1) (cap : volume B (X^10) ≤ volume B 1 * log X)
    {x : G} (hx : x ∈ B.sets 1) (nx : x ≠ 1) (no : ¬ LargeClass x) :
    ∃ z : G, LargeClass z ∧ ∀ C : Finset G, (∀ g ∈ B.sets (X^10), g*z = z*g → g ∈ C) →
      volume B 1 / 8 ≤ log C.card := by
  classical
  let : Finite V := finiteSpace K V
  have n := a.degree.trans size
  have one : 1 ≤ X := by linarith only [n,a.high]
  obtain ⟨r,hr,le,stable⟩ := slow one high B (by linarith) cap
  have r1 := (one_le_pow₀ one).trans hr
  have rp : 0 ≤ r := by linarith
  obtain ⟨z,hz,large,small⟩ := middle a na gen size hx nx no
  obtain ⟨μ,short,s⟩ := walk a.onto a.irreducible (by linarith [a.high]) gen
  have tr := (Amplify.budget a.high n).1.trans hr
  have h := Recording.commutators a.toCover s short (by positivity) rp (B.mono hr hz) small
  have bd := mono B (s:=12*r+6*Mixing.steps (finrank K V)) (r:=20*r) (by positivity)
    (by linarith only [tr,rp])
  refine ⟨p z,large,?_⟩
  intro C cover
  have l := log_fiber rp (show 2*r ≤ X^10 by linarith) cover
  have u := mono B zero_le_one r1
  unfold volume at *
  linarith only [big,stable,h,bd,l,u]


end BabaiDiameter.ShortClass
