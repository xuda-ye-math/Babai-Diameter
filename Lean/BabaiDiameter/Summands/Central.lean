import BabaiDiameter.Summands.Internal
import BabaiDiameter.Summands.Correction

/-! A bound on the number of central-cover factors under minimum displacement. -/
set_option autoImplicit false
namespace BabaiDiameter.Summands
open Subgroup Module
open scoped commutatorElement
variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {A : Subgroup G} {ρ : Representation ℂ G V} {W : Submodule ℂ V}
open Sections
variable {T : ι → Type*} [∀ i, Group (T i)] {q : G →* (∀ i, T i)}
  {D : Subgroup G} {S : Set ι} {F : BallSystem G} {r : ℝ}
open Matrix Blocks Detection Diagonal
variable {I : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {s Y X k b : ℝ}

open Real
variable [Finite G] [Finite ι] [∀ i, IsSimpleGroup (T i)]

theorem central (na : ∀ i, ¬ IsMulCommutative (T i)) (h : Chart F s Y M) (p : Lower F s Y M b)
    (c : Cover F q (block T S) (s*Y^26) D) :
    (Nat.card S:ℝ)*b ≤ 32*log (Fintype.card I)*Fintype.card I := by
  let : Fintype S := Fintype.ofFinite _
  obtain ⟨σ,_,t⟩ := h.faithful D (fun _ m => h.mono (c.short _ m) (by decide))
  let B := fun i : S => internal q D i.val
  have n : ∀ i, (B i).Normal := fun i => normal i.val
  have f : ∀ i, Group.IsPerfect (B i) := fun i => perfect c na i.2
  have com : ∀ i j, i ≠ j → ⁅B i,B j⁆ = ⊥ :=
    fun _ _ e => commute c (fun u => e (Subtype.ext u))
  choose x mem ne using fun i : S => exists_ne_one c na i.2
  have le (i : S) (_ : i ∈ Finset.univ) :=
    lower h p (h.mono (c.short _ (x i).2) (by decide)) (ne i) (t (x i))
  have a := Finset.sum_le_sum (s:=Finset.univ) le
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at a
  rw [Nat.card_eq_fintype_card]
  linarith only [a,whole com mem σ]

end BabaiDiameter.Summands
