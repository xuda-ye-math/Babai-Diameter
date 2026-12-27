import BabaiDiameter.Records.Detection
import BabaiDiameter.Passes.Generation

/-! The logarithmic cost of an automorphism or a coset of inner automorphisms. -/
set_option autoImplicit false
namespace BabaiDiameter.Records
open Subgroup FactorAction Coordinates
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G α β ι : Type*} [Group G] {V : BallSystem G} {s t r X : ℝ} {S : Finset G}
  {T : ι → Type*} [∀ i, Group (T i)] {i j : ι} {x y : G}
  {q : G →* MulAut (∀ i, T i)} {u : ∀ i, T i} {I M : Set ι}

universe u
variable {b : ℕ}
theorem log_index (outer : Passes.OuterIndex.{u} b)
    {L : Type u} [Group L] [Finite L] [IsSimpleGroup L] (na : ¬ IsMulCommutative L) :
    log (inn L).index ≤ (b:ℝ)*log (2+log (Nat.card L)) := by
  have p := log_le_log (Nat.cast_pos.mpr index_pos) (outer L na)
  rwa [log_pow] at p

theorem log_aut (outer : Passes.OuterIndex.{u} b)
    {L : Type u} [Group L] [Finite L] [IsSimpleGroup L] (na : ¬ IsMulCommutative L) :
    log (Nat.card (MulAut L)) ≤ (1+3*(b:ℝ))*log (Nat.card L) := by
  have a : log (Nat.card (inn L)) ≤ log (Nat.card L) :=
    InnerKernel.size_quotient (MulAut.conj (G:=L)).rangeRestrict_surjective le_rfl
  have l : 1/2 ≤ log (Nat.card L) := Vtlean.NonVN.half_le_log_two.trans
    (log_le_log (by norm_num) (by
      let : Fintype L := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast (Fintype.one_lt_card (α:=L))))
  have v : log (2+log (Nat.card L)) ≤ 3*log (Nat.card L) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  rw [← (inn L).card_mul_index,Nat.cast_mul,Real.log_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr index_pos.ne')]
  linarith only [log_index outer na,a,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) b)]

theorem index_cost (outer : Passes.OuterIndex.{u} b)
    {L : Type u} [Group L] [Finite L] [IsSimpleGroup L] (na : ¬ IsMulCommutative L)
    (big : 2 ≤ X) (sz : log (Nat.card L) ≤ X) :
    log (inn L).index ≤ 2*(b:ℝ)*log X := by
  have p := log_le_log (by linarith only [Layers.card_log L] : 0 < 2+log (Nat.card L))
    (by nlinarith only [big,sz] : 2+log (Nat.card L) ≤ X^2)
  rw [log_pow,Nat.cast_ofNat] at p
  linarith only [log_index outer na,mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) b)]


end BabaiDiameter.Records
