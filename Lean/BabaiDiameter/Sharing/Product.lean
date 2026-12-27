import BabaiDiameter.Sharing.Cost

/-! A logarithmic bound for the number of nontrivial factors of a product. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}

theorem count [Finite ι]
    (S : Set ι) (T : ι → Type*) [∀ i, Group (T i)] [∀ i, Finite (T i)] [∀ i, Nontrivial (T i)] :
    (S.ncard:ℝ) ≤ 2 * log (Nat.card (∀ i : S, T i)) := by
  let : Fintype S := Fintype.ofFinite _
  have low (i : S) (_ : i ∈ Finset.univ) : (1:ℝ) ≤ 2 * log (Nat.card (T i)) := by
    linarith only [Length.two (Finite.one_lt_card (α:=T i))]
  have t := Finset.sum_le_sum (s:=Finset.univ) low
  rw [Nat.card_pi,Nat.cast_prod,Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    ← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,← Finset.mul_sum] using t

theorem by_index [Finite G] [Finite H] (f : G →* H) (onto : Function.Surjective f)
    (le : A ≤ f.ker) : Nat.card H ≤ A.index := by
  have t := Subgroup.index_antitone le
  rwa [index_ker,f.range_eq_top_of_surjective onto,Subgroup.card_top] at t

end BabaiDiameter.Sharing
