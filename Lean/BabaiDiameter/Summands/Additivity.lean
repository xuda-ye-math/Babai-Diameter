import BabaiDiameter.Summands.Fixed
import BabaiDiameter.Blocks.Weight

/-! Squared Frobenius displacement is additive in an orthogonal direct sum. -/
set_option autoImplicit false
namespace BabaiDiameter.Summands
open Subgroup Module
open scoped commutatorElement
variable {G V ι : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {A : Subgroup G} {ρ : Representation ℂ G V} {W : Submodule ℂ V}
open Matrix UnitaryRep Finset
variable {I J : Type*} [Fintype I] [DecidableEq I] {σ : UnitaryRep G I}
  {B : ι → Subgroup G} {x : ι → G}

theorem four (σ : UnitaryRep G I) (g : G) : (σ g - 1).frobeniusNorm^2 ≤ 4*Fintype.card I := by
  rw [frobeniusNorm_sq,sum_comm]
  have t := sum_le_sum (s:=univ) fun j _ =>
    Blocks.column_diff (σ.mem_unitaryGroup g) (one_mem _) j
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using t

variable [Fintype J] {d : J → ℕ} {τ : ∀ j, UnitaryRep G (Fin (d j))}
  {U : ∀ j, Matrix I (Fin (d j)) ℂ} (h : σ.IsDecomposition τ U)
include h

theorem dimensions : Fintype.card I = ∑ j, d j := by
  have c := h.character_eq 1
  simp only [character,map_one,trace_one,Fintype.card_fin] at c
  exact_mod_cast c

theorem displacement (g : G) :
    (σ g - 1).frobeniusNorm^2 = ∑ j, (τ j g - 1).frobeniusNorm^2 := by
  apply Complex.ofReal_injective
  have t₁ {K : Type} [Fintype K] (A : Matrix K K ℂ) : (Aᴴ*A).trace = ((A.frobeniusNorm^2:ℝ):ℂ) :=
    trace_conjTranspose_mul_self_eq_frobeniusNorm_sq A
  rw [Complex.ofReal_sum,← show (((σ g-1)ᴴ * (σ g-1)).trace) =
      (((σ g-1).frobeniusNorm^2:ℝ):ℂ) from trace_conjTranspose_mul_self_eq_frobeniusNorm_sq _]
  simp only [← t₁]
  apply h.trace_eq_sum
  intro j
  have t (y : G) : (σ y-1)*U j = U j*(τ j y-1) := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.intertwines]
  rw [conjTranspose_sub,conjTranspose_sub,conjTranspose_one,conjTranspose_one,← σ.apply_inv,← (τ j).apply_inv,
    Matrix.mul_assoc,t,← Matrix.mul_assoc,t,Matrix.mul_assoc]

end BabaiDiameter.Summands
