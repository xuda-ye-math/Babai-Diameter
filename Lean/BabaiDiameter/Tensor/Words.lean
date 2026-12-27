import Mathlib.Data.Sym.Card
import BabaiDiameter.Phases.Gram

/-! Symmetric powers indexed by multisets, without choosing a tensor basis. -/
set_option autoImplicit false
namespace BabaiDiameter.Tensor
open Matrix Finset Real
open scoped ComplexConjugate Classical
variable {I J : Type*} [Fintype I] [Fintype J] {n d : ℕ} {z t Y : ℝ} {K : Matrix J J ℂ}

def monomial (f : I → ℂ) (a : Sym I n) := ((a : Multiset I).map f).prod

omit [Fintype I] in
theorem cons (f : I → ℂ) (i : I) (a : Sym I n) :
    monomial f (Sym.cons i a) = f i * monomial f a := by
  rw [monomial,Sym.coe_cons,Multiset.map_cons,Multiset.prod_cons]
  rfl

theorem expansion (f : I → ℂ) (n : ℕ) :
    ∃ g : Sym I n → ℂ, ∀ x : I → ℂ,
      (∑ i, x i * f i)^n = ∑ a, monomial x a * g a := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1,fun x => ?_⟩
    have t : (default : Sym I 0) = Sym.nil := Subsingleton.elim _ _
    rw [pow_zero,Fintype.sum_unique,t]
    simp [monomial]
  | succ n ih =>
    obtain ⟨g,h⟩ := ih
    let b : I × Sym I n → Sym I (n+1) := fun p => Sym.cons p.1 p.2
    let w := fun p : I × Sym I n => f p.1 * g p.2
    refine ⟨fun a => ∑ p ∈ univ with b p = a, w p,fun x => ?_⟩
    calc
      _ = ∑ p : I × Sym I n, monomial x (b p) * w p := by
        rw [pow_succ',h,Fintype.sum_prod_type,sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        dsimp only [b,w]
        rw [cons]
        ring
      _ = _ := by
        rw [← sum_fiberwise univ b (fun p => monomial x (b p) * w p)]
        apply sum_congr rfl
        intro a _
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]

end BabaiDiameter.Tensor
