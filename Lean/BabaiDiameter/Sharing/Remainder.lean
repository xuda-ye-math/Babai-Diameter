import BabaiDiameter.Sharing.Columns
import BabaiDiameter.Sharing.Permutations
import BabaiDiameter.Detection.Three

/-! Only the product lifted to the short central cover remains to be counted. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}
open Detection Blocks
attribute [local irreducible] Length.stretch
variable {I : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {V : BallSystem G} {s Y X k b : ℝ} {U : Finset G} {W : Subgroup G}
  [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [Finite G]

theorem split_card (A : Set ι) :
    (Nat.card ι:ℝ) = (Nat.card (Aᶜ : Set ι):ℝ) + Nat.card A := by
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,← Nat.cast_add,Set.ncard_compl_add_ncard]

theorem finite_actions [Group.IsSolvable δ.ker]
    (r : Regime k X) (na : ∀ i, ¬ IsMulCommutative (T i))
    (h : Chart V s (Length.stretch X) M) (p : Lower V s (Length.stretch X) M b)
    (g : Layers.Generating V U s X) (a : ∀ z, ∃ x ∈ U, δ x = z) :
    ∃ S : Set ι, (Nat.card ι:ℝ)*b ≤ 288 * Fintype.card I * log (2*Fintype.card I)^2 +
      Nat.card S * b ∧ ∃ W, Cover V δ (block T S) (s*Length.stretch X^26) W := by
  have : Nonempty I := h.model.dimension
  obtain ⟨D,n,_,two,capt,F,sub,_,_,_,cl⟩ := Length.central_layers r g δ.ker
  obtain ⟨Z,z,J,d,e,σ,χ,u⟩ := Columns.setting h D two
  let : Fintype J := Fintype.ofSurjective e u.onto
  obtain ⟨E,R,w⟩ := u.common
  have gen : Layers.Controlled V (s*Length.stretch X^40) D := ⟨F,cl,Finset.coe_subset.mpr sub⟩
  obtain ⟨A,B,L₁,L₂,v,t,l⟩ := three r na u (p.basis z) g.size w gen capt g.short a
  have one := permutations (fun i : (Aᶜ : Set ι) => na i) u.onto v
  have two := columns (fun i : (Bᶜ : Set A) => na i.val) u w.small t
  refine ⟨nested B,?_,l⟩
  rw [nested_card,split_card A,split_card B]
  linarith only [one,two]

end BabaiDiameter.Sharing
