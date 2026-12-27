import BabaiDiameter.Moments.Complex

/-! A five-point law with circular second and fourth moments. The extra atom
at zero gives the factor two in the radial fourth moment. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Complex
open scoped ComplexConjugate

noncomputable def halves {α : Type*} (μ ν : Law α) : Law α :=
  (coin (1/2)).bind fun b => if b then μ else ν

theorem ex_halves {α : Type*} (μ ν : Law α) (f : α → ℝ) :
    (halves μ ν).ex f = (μ.ex f + ν.ex f)/2 := by
  rw [halves,Law.ex_bind,ex_coin (by norm_num) (by norm_num)]
  simp only [ite_true,Bool.false_eq_true,ite_false]
  ring

theorem cx_halves {α : Type*} (μ ν : Law α) (f : α → ℂ) :
    cx (halves μ ν) f = (cx μ f + cx ν f)/2 := by
  apply Complex.ext <;> simp [cx_re,cx_im,ex_halves]

noncomputable def five : Law ℂ :=
  halves (Law.pure 0) (halves
    (halves (Law.pure (1+I)) (Law.pure (-1-I)))
    (halves (Law.pure (1-I)) (Law.pure (-1+I))))

theorem five_two (a b u v : ℂ) :
    cx five (fun z => conj (a+z*u) * (b+z*v)) = conj a*b+conj u*v := by
  simp only [five,cx_halves,cx_pure,map_add,map_zero,map_one,map_mul,map_neg,map_sub,conj_I]
  ring_nf
  rw [I_sq]
  ring

set_option maxHeartbeats 1200000 in
theorem five_four (a b c d u v w y : ℂ) :
    cx five (fun z => conj (a+z*u) * (b+z*v) * (conj (c+z*w) * (d+z*y))) =
      conj a*b*(conj c*d) + conj u*v*(conj c*d) + conj w*y*(conj a*b) +
      conj u*y*(conj c*b) + conj w*v*(conj a*d) + 2*(conj u*v*(conj w*y)) := by
  simp only [five,cx_halves,cx_pure,map_add,map_zero,map_one,map_mul,map_neg,map_sub,conj_I]
  ring_nf
  rw [show I^4 = 1 by rw [show I^4 = (I^2)^2 by ring,I_sq]; norm_num]
  rw [I_sq]
  ring

set_option maxHeartbeats 1200000 in
theorem five_six (a u : ℂ) :
    (five.ex fun z => ‖a+z*u‖^6) =
      ‖a‖^6 + 9*‖u‖^2*‖a‖^4 + 18*‖u‖^4*‖a‖^2 + 4*‖u‖^6 := by
  have p6 (x : ℂ) : ‖x‖^6 = (x.re*x.re+x.im*x.im)^3 := by
    rw [← normSq_apply,normSq_eq_norm_sq]; ring
  have p4 (x : ℂ) : ‖x‖^4 = (x.re*x.re+x.im*x.im)^2 := by
    rw [← normSq_apply,normSq_eq_norm_sq]; ring
  simp only [five,ex_halves,Law.ex_pure,p6,p4,Complex.sq_norm,normSq_apply,
    add_re,add_im,mul_re,mul_im,sub_re,sub_im,neg_re,neg_im,zero_re,zero_im,
    one_re,one_im,I_re,I_im]
  ring

end BabaiDiameter.Moments
