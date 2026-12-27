import BabaiDiameter.Radial.Paths

/-! Exact cancellation of mixed terms in a predictable sum. -/
set_option autoImplicit false
namespace BabaiDiameter.Radial
open Matrix Finset
variable {α I G : Type*} [Group G] [Fintype I] [Fintype α] {μ : Law α} {f : α → I → ℂ}

theorem dot_zero (hf : mean μ f = 0) (u : I → ℂ) : (μ.ex fun a => dot u (f a)) = 0 := by
  rw [← dot_mean,hf]
  simp [dot]

theorem orthogonal (hf : mean μ f = 0) (u : I → ℂ) :
    (μ.ex fun a => l2Norm (u+f a)^2) = l2Norm u^2 + energy μ f := by
  simp only [add_sq,Law.ex_add,Law.ex_const_mul,Law.ex_const,dot_zero hf,mul_zero,add_zero,energy]

theorem zero_apply (hf : mean μ f = 0) (P : Matrix I I ℂ) :
    mean μ (fun x => P *ᵥ f x) = 0 := by rw [mean_mulVec,hf,mulVec_zero]

theorem zero_of_dot (h : ∀ u, (μ.ex fun x => dot u (f x)) = 0) : mean μ f = 0 := by
  apply l2Norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← dot_self,dot_mean,h]

variable [DecidableEq I] (e : α → G) (U : UnitaryAction G I)

theorem mart_mean (hf : mean μ f = 0) (n : ℕ) :
    mean (sample μ n) (mart e U f) = 0 := by
  induction n with
  | zero =>
    change mean (sample μ 0) (fun _ => (0 : I → ℂ)) = 0
    exact mean_const _ _
  | succ n ih =>
    apply zero_of_dot
    intro u
    have ad (v w : I → ℂ) : dot u (v+w) = dot u v + dot u w := by
      simp only [dot,dotProduct_add,Complex.add_re]
    rw [ex_snoc]
    simp only [mart_snoc,ad,Law.ex_add,Law.ex_const,dot_zero (zero_apply hf _),add_zero]
    exact dot_zero ih _

theorem mart_energy (hf : mean μ f = 0) (n : ℕ) :
    energy (sample μ n) (mart e U f) = n * energy μ f := by
  induction n with
  | zero => simp only [energy,mart,l2Norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,Law.ex_const,Nat.cast_zero,zero_mul]
  | succ n ih =>
    have h (v : I → ℂ) (g : G) :
        (μ.ex fun a => l2Norm (v+U.rep g *ᵥ f a)^2) = l2Norm v^2 + energy μ f := by
      rw [orthogonal (zero_apply hf (U.rep g))]
      simp only [energy,l2Norm_unitary_mulVec (U.unitary g)]
    rw [energy,ex_snoc]
    simp only [mart_snoc,h,Law.ex_add,Law.ex_const,Nat.cast_succ,add_mul,one_mul]
    exact congrArg (· + energy μ f) ih

omit [Fintype α] in
theorem mart_projection (μ : Law G) [Fintype G] {b : G → I → ℂ} (hf : mean μ b = 0)
    (P : Matrix I I ℂ) (n : ℕ) :
    energy (sample μ n) (fun x => P *ᵥ mart id U b x) =
      ∑ j ∈ range n, (steps μ j).ex fun g => energy μ (fun a => P *ᵥ U.rep g *ᵥ b a) := by
  induction n with
  | zero =>
    simp only [energy,mart,mulVec_zero,l2Norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,Law.ex_const,range_zero,sum_empty]
  | succ n ih =>
    rw [energy,ex_snoc,sum_range_succ,← ih]
    simp only [mart_snoc,mulVec_add,orthogonal (zero_apply (zero_apply hf _) P)]
    rw [Law.ex_add,← endpoint_law]
    rfl

end BabaiDiameter.Radial
