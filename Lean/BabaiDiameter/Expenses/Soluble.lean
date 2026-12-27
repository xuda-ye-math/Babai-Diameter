import BabaiDiameter.Packing.Pullback

/-! Short lifts of any soluble subgroup can all be counted in one soluble preimage. -/
set_option autoImplicit false
namespace BabaiDiameter.Expenses
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}
open Finset Packing
variable {t U R D : ℝ}

def SolubleBound (F : BallSystem G) (s U : ℝ) : Prop :=
  ∀ (W : Subgroup G) [Group.IsSolvable W] (A : Finset G), A.Nonempty →
    A ⊆ F.sets s → (∀ x ∈ A, x ∈ W) → log A.card ≤ U

variable {P : Type*} [Group P] {q : G →* P} [Group.IsSolvable q.ker]

theorem solvable [Group.IsSolvable H] {a : H →* P} (inj : Function.Injective a) :
    Group.IsSolvable (a.range.comap q) := by
  let h := pull q inj
  have : Group.IsSolvable h.ker := kernel inj
  exact Group.isSolvable_of_ker_le_range h.ker.subtype h (by rw [Subgroup.range_subtype])

theorem subgroup_cost [Finite H] [Group.IsSolvable H] {a : H →* P} (inj : Function.Injective a)
    (l : Lifts.Lift F s q) (pay : SolubleBound F s U) : log (Nat.card H) ≤ U := by
  classical
  let : Fintype H := Fintype.ofFinite _
  let D := a.range.comap q
  have : Group.IsSolvable D := solvable inj
  choose y hy e using fun z => l (a z)
  have yi : Function.Injective y := fun x z t =>
    inj ((e x).symm.trans ((congrArg q t).trans (e z)))
  have t := pay D (univ.image y) (univ_nonempty.image _)
    (by rintro _ m; obtain ⟨x,_,rfl⟩ := mem_image.mp m; exact hy x)
    (by rintro _ m; obtain ⟨x,_,rfl⟩ := mem_image.mp m; exact ⟨x,(e x).symm⟩)
  rwa [card_image_of_injective _ yi,card_univ,← Nat.card_eq_fintype_card] at t

end BabaiDiameter.Expenses
