import BabaiDiameter.Caps.Rare

/-! The tested covariance formula has a strict saving off the cap. -/
set_option autoImplicit false
namespace BabaiDiameter.Moments
open Matrix Finset Real
open scoped ComplexConjugate
variable {α I : Type*} [Fintype I] {ν : Law (I → ℂ)} {τ η t E : ℝ} {w : I → ℂ}
  {μ : Law α} {v : α → I → ℂ} {n r k : ℕ}

theorem Comparable.middle (cmp : Comparable μ v n t E) :
    correlation μ v (2*n) ≤ t^(2*n) := by
  have tp := cmp.pos
  rw [← sq_le_sq₀ (correlation_nonneg _ _ _) (by positivity)]
  have le := (μ.prod μ).ex_sq_le (fun x => ‖ip (v x.1) (v x.2)‖^(2*n))
  simp only [Law.ex_prod,← pow_mul,show 2*n*2=4*n by omega] at le
  rw [← pow_mul,show 2*n*2=4*n by omega]
  exact le.trans cmp.upper

theorem modified_bound (tp : 0 ≤ τ) (hs : η ≤ 1) {u b : I → ℂ}
    (a1 : ‖ip u w‖^2 ≤ (1-η)*t) (a2 : ‖ip b w‖^2 ≤ (1-η)*t) :
    ‖modified w τ u b‖ ≤ (1+(2-η)*τ) * (max ‖ip u b‖ t)^2 := by
  let z := max ‖ip u b‖ t
  have p : 0 ≤ z := le_max_of_le_left (norm_nonneg _)
  have one : ‖ip u b‖ ≤ z := le_max_left _ _
  have pair : ‖ip u w‖ * ‖ip w b‖ ≤ (1-η)*z := by
    rw [ip_swap w b,Complex.norm_conj]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith : 0 ≤ 1-η))
    linarith only [a1,a2,sq_nonneg (‖ip u w‖-‖ip b w‖)]
  rw [modified,norm_mul,Complex.norm_conj]
  change _ ≤ _*z^2
  rw [sq z,← mul_assoc _ z z]
  apply mul_le_mul _ one (norm_nonneg _) (mul_nonneg (by nlinarith) p)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg tp,
    Real.norm_of_nonneg (add_nonneg zero_le_one tp)]
  linarith only [mul_le_mul_of_nonneg_left pair tp,one,mul_le_mul_of_nonneg_left one tp]

theorem off_cap_pair (P : α → Prop) [DecidablePred P]
    (hp : ∀ i, P i → ‖ip (v i) w‖^2 ≤ (1-η)*t) (tp : 0 ≤ τ) (hs : η ≤ 1)
    (pos : 0 < t) (i j : α) (r k : ℕ) :
    ‖conj (mask P i)*mask P j*((‖ip (v i) (v j)‖^(2*r):ℝ):ℂ)*
      modified w τ (v i) (v j)^k‖ ≤
      (1+(2-η)*τ)^k * (‖ip (v i) (v j)‖^(2*(r+k)) + t^(2*(r+k))) := by
  have bp : 0 < 1+(2-η)*τ := by nlinarith
  let z := ‖ip (v i) (v j)‖
  have zp : 0 ≤ z := norm_nonneg _
  by_cases pi : P i
  · by_cases pj : P j
    · rw [mask,mask,ite_eq_left pi,ite_eq_left pj,map_one,one_mul,one_mul,norm_mul,
        Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_pow]
      apply le_trans (mul_le_mul (pow_le_pow_left₀ zp (le_max_left z t) (2*r))
        (pow_le_pow_left₀ (norm_nonneg _) (modified_bound tp hs (hp i pi) (hp j pj)) k)
        (by positivity) (by positivity))
      rw [mul_pow,← pow_mul,mul_left_comm,← pow_add,← Nat.mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total z t with l | l
      · rw [max_eq_right l]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left l]
        exact le_add_of_nonneg_right (by positivity)
    · simp only [mask,ite_eq_right pj,mul_zero,zero_mul,norm_zero]
      positivity
  · simp only [mask,ite_eq_right pi,map_zero,zero_mul,norm_zero]
    positivity

theorem off_cap (P : α → Prop) [DecidablePred P]
    (hp : ∀ i, P i → ‖ip (v i) w‖^2 ≤ (1-η)*t) (h : Design ν)
    (hw : l2Norm w = 1) (tp : 0 ≤ τ) (hs : η ≤ 1)
    (cmp : Comparable μ v n t E) (eq : n=r+k) :
    fixedValue μ v (mask P) ν r (test w τ (n:=k)) ≤ 2*(1+(2-η)*τ)^k*t^(2*n) := by
  subst n
  rw [← Complex.ofReal_re (fixedValue _ _ _ _ _ _),fixed_expand _ _ _ h hw tp]
  refine (Complex.re_le_norm _).trans ((cx_norm μ _).trans ?_)
  apply le_trans (μ.ex_mono (fun i => (cx_norm μ _).trans
    (μ.ex_mono (fun j => off_cap_pair P hp tp hs cmp.pos i j r k))))
  simp only [Law.ex_const_mul,Law.ex_add,Law.ex_const]
  have bp : 0 < 1+(2-η)*τ := by nlinarith
  have l := mul_le_mul_of_nonneg_left cmp.middle (pow_nonneg bp.le k)
  unfold correlation at l
  linarith only [l]

end BabaiDiameter.Moments
