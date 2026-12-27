import BabaiDiameter.Conjugacy.Positive
import BabaiDiameter.Moments.Design
import BabaiDiameter.Moments.Tape

/-! Test the positive kernel against an exact Gram factor for even correlation powers. -/
set_option autoImplicit false
namespace BabaiDiameter.Conjugacy
open Finset Moments
open scoped ComplexConjugate
variable {G : Type*} [Group G] {I : Type*} [Fintype I] {ν : Law (I → ℂ)}
  {α : Type*} (q : Law α) (v : α → I → ℂ) (m : ℕ)

theorem integrated_pair (h : Design ν) (a b : I → ℂ) :
    (tapeLaw ν m).ex (fun z => (conj (kernel a z) * kernel b z).re) =
      ‖ip a b‖^(2*m) := by
  rw [← cx_re,h.kernel_two,Complex.ofReal_re]

theorem integrated_square (h : Design ν) :
    (tapeLaw ν m).ex (fun z => ‖cx q (fun a => kernel (v a) z)‖^2) =
      (q.prod q).ex (fun p => ‖ip (v p.1) (v p.2)‖^(2*m)) := by
  simp only [mean_sq]
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun _ => integrated_pair m h _ _

theorem Data.schur (d : Data G) {μ : Law G} (hq : μ.support ⊆ d.A)
    (w : G → I → ℂ) (n : ℕ) :
    (μ.prod μ).ex (fun p => ‖ip (w p.1) (w p.2)‖^(2*n)) ≤
    (μ.prod μ).ex (fun p => d.N (p.1⁻¹*p.2) * ‖ip (w p.1) (w p.2)‖^(2*n)) := by
  obtain ⟨ρ,h⟩ := exists_design I
  rw [← integrated_square μ w n h]
  apply le_trans ((tapeLaw ρ n).ex_mono (fun z => d.positive hq (fun a => kernel (w a) z)))
  rw [Law.ex_comm]
  apply le_of_eq
  refine Law.ex_congr _ fun p => ?_
  rw [Law.ex_const_mul,integrated_pair n h]

end BabaiDiameter.Conjugacy
