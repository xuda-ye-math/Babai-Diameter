import BabaiDiameter.Conjugacy.Kernel

/-! The constant component of a family of finitely supported probability vectors. -/
set_option autoImplicit false
namespace BabaiDiameter.Conjugacy
open Finset Moments
open scoped ComplexConjugate
variable {α β : Type*} (q : Law α) (f : α → ℂ)

theorem mean_sq :
    ‖cx q f‖^2 = (q.prod q).ex fun p => (conj (f p.1) * f p.2).re := by
  rw [← Complex.ofReal_re (‖cx q f‖^2),← norm_as_square,← cx_re,cx_prod]
  simp only [cx_left,cx_right,cx_conj]

theorem weight_sq (w : α → ℝ) :
    ‖cx q (fun a => (w a:ℂ)*f a)‖^2 =
      (q.prod q).ex fun p => w p.1 * w p.2 * (conj (f p.1) * f p.2).re := by
  rw [mean_sq]
  refine Law.ex_congr _ fun p => ?_
  rw [map_mul,Complex.conj_ofReal,show (w p.1:ℂ) * conj (f p.1) * (w p.2 * f p.2) =
    ((w p.1*w p.2:ℝ):ℂ) * (conj (f p.1) * f p.2) by push_cast; ring,Complex.re_ofReal_mul]

theorem partition_sq (s : Finset β) (w : α → β → ℝ)
    (h : ∀ a ∈ q.support, ∑ z ∈ s, w a z = 1) :
    ‖cx q f‖^2 ≤ s.card *
      (q.prod q).ex (fun p => (∑ z ∈ s, w p.1 z * w p.2 z) *
        (conj (f p.1) * f p.2).re) := by
  let L := fun z a => (w a z : ℂ) * f a
  have rep : cx q f = ∑ z ∈ s, cx q (L z) := by
    rw [← cx_sum]
    apply sum_congr rfl
    intro a ha
    simp only [L,← sum_mul,← Complex.ofReal_sum,h a ha,Complex.ofReal_one,one_mul]
  rw [rep]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  apply le_trans sq_sum_le_card_mul_sum_sq
  apply le_of_eq
  congr 1
  simp only [sum_mul]
  rw [Law.ex_sum (q.prod q) s (fun z p => w p.1 z * w p.2 z * (conj (f p.1) * f p.2).re)]
  exact sum_congr rfl fun z _ => weight_sq q f (fun a => w a z)

end BabaiDiameter.Conjugacy
