import BabaiDiameter.Smoothing.Action

/-! Second moments of finite vector distributions. Trace-norm comparison
uses a coupling of the original vectors, without a dimension factor. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Finset Real
open scoped ComplexOrder
variable {I α β : Type*} [Fintype I] [Fintype α] [Fintype β]

noncomputable def outer (w : I → ℂ) : Matrix I I ℂ := vecMulVec w (star w)
noncomputable def moment (μ : Law α) (f : α → I → ℂ) := matMean μ (fun x => outer (f x))

omit [Fintype I] in
theorem outer_pos (w : I → ℂ) : (outer w).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem outer_trace (w : I → ℂ) : (outer w).trace.re = l2Norm w ^ 2 := by
  rw [outer,trace_vecMulVec,dotProduct_comm,star_dotProduct_self_eq_l2Norm_sq]
  rfl

theorem turn_outer {G : Type*} [Group G] [DecidableEq I] (U : UnitaryAction G I)
    (g : G) (w : I → ℂ) : U.turn g (outer w) = outer (U.rep g *ᵥ w) := by
  rw [UnitaryAction.turn,outer,mul_vecMulVec,vecMulVec_mul,outer,star_mulVec]

omit [Fintype I] in
theorem moment_pos (μ : Law α) (f : α → I → ℂ) : (moment μ f).PosSemidef :=
  matMean_pos _ fun _ => outer_pos _

theorem moment_trace (μ : Law α) (f : α → I → ℂ) :
    (moment μ f).trace.re = μ.ex fun x => l2Norm (f x) ^ 2 := by
  simp only [moment,trace_matMean,outer_trace]

theorem moment_map (μ : Law α) (g : α → β) (f : β → I → ℂ) :
    moment (μ.map g) f = moment μ (fun x => f (g x)) := by
  apply hs_ext
  intro M
  simp only [moment,hs_matMean,Law.ex_map]

omit [Fintype I] in
theorem moment_dominated {μ ν : Law α} {c : ℝ} (h : Dominated μ ν c) (f : α → I → ℂ) :
    (c • moment ν f - moment μ f).PosSemidef := by
  simp only [moment,matMean,Finset.smul_sum,smul_smul,← sum_sub_distrib,← sub_smul]
  exact posSemidef_sum _ (fun x _ => (outer_pos _).smul (sub_nonneg.mpr (h x)))

variable [DecidableEq I]

theorem traceNorm_matMean (μ : Law α) (f : α → Matrix I I ℂ) :
    (matMean μ f).traceNorm ≤ μ.ex fun x => (f x).traceNorm := by
  unfold matMean
  apply (traceNorm_sum_le _ _).trans_eq
  simp only [traceNorm_real_smul,abs_of_nonneg (μ.mass_nonneg _),Law.ex_eq_sum_mass]

theorem moment_change (μ : Law α) (f g : α → I → ℂ) :
    (moment μ f - moment μ g).traceNorm ^ 2 ≤
      (μ.ex fun x => l2Norm (f x - g x)^2) *
        (2 * ((moment μ f).trace.re + (moment μ g).trace.re)) := by
  let p := fun x => l2Norm (f x - g x)
  let q := fun x => l2Norm (f x + g x)
  have le : (moment μ f - moment μ g).traceNorm ≤ μ.ex (fun x => p x * q x) := by
    rw [moment,moment,← matMean_sub]
    exact (traceNorm_matMean μ _).trans (μ.ex_mono fun x => traceNorm_vecMulVec_sub_le _ _)
  apply ((pow_le_pow_left₀ (traceNorm_nonneg _) le 2).trans (μ.ex_mul_sq_le p q)).trans
  apply mul_le_mul_of_nonneg_left _ (μ.ex_nonneg _ fun _ => sq_nonneg _)
  rw [moment_trace,moment_trace,← Law.ex_add,← Law.ex_const_mul]
  exact μ.ex_mono fun x => l2Norm_add_sq_le _ _

theorem distance_with_domination {A B C : Matrix I I ℂ} {c : ℝ} (hc : 1 ≤ c)
    (hp : C.PosSemidef) (ht : A.trace.re = C.trace.re) (dom : (c • C - B).PosSemidef) :
    (A-C).traceNorm ≤ 2 * (A-B).traceNorm + 2 * (c-1) * C.trace.re := by
  have le := (Complex.re_le_norm (A-B).trace).trans (norm_trace_le_traceNorm _)
  rw [trace_sub,Complex.sub_re,ht] at le
  have h := traceNorm_sub_le_add_sub B (c • C) C
  rw [traceNorm_sub_comm B (c • C),dom.traceNorm_eq,RCLike.re_to_complex,trace_sub,Complex.sub_re,
    trace_smul,Complex.smul_re,smul_eq_mul,
    show c • C - C = (c-1) • C by rw [sub_smul,one_smul],traceNorm_real_smul,
    abs_of_nonneg (sub_nonneg.mpr hc),hp.traceNorm_eq,RCLike.re_to_complex] at h
  linarith only [le,h,traceNorm_sub_le_add_sub A B C]

end BabaiDiameter
