import BabaiDiameter.LogLog.ScreenModel

/-! Square factors of averaged density matrices and convex mixtures. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen
open Matrix Real HS Moments
open scoped ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] {v u : Matrix I I ℂ}

theorem op_square (v : Matrix I I ℂ) : (v*vᴴ).opNorm = v.opNorm^2 :=
  opNorm_self_mul_conjTranspose v

theorem mix_pair (av : v.frobeniusNorm = 1) (au : u.frobeniusNorm = 1)
    {δ : ℝ} (dp : 0 ≤ δ) (ds : δ ≤ 1) :
    ∃ y : Matrix I I ℂ, y.frobeniusNorm = 1 ∧
      y.opNorm^2 ≤ (1-δ)*v.opNorm^2+δ*u.opNorm^2 ∧
      (∀ A : Matrix I I ℂ, (A*y).frobeniusNorm^2 =
        (1-δ)*(A*v).frobeniusNorm^2+δ*(A*u).frobeniusNorm^2) ∧
      ∀ A : Matrix I I ℂ, pair y (A*y) =
        (1-δ : ℝ) • pair v (A*v)+δ • pair u (A*u) := by
  let ρ := (1-δ) • (v*vᴴ) + δ • (u*uᴴ)
  have dm := sub_nonneg.mpr ds
  have state : ρ ∈ states I := by
    refine ⟨((density av).1.smul dm).add ((density au).1.smul dp), ?_⟩
    unfold ρ
    rw [trace_add,trace_smul,trace_smul,(density av).2,
      (density au).2,← add_smul,sub_add_cancel,one_smul]
  obtain ⟨y,eq⟩ := state_factor state
  have pairs (A : Matrix I I ℂ) :
      pair y (A*y) = (1-δ : ℝ) • pair v (A*v)+δ • pair u (A*u) := by
    rw [pair,pair,pair,← state_factor_trace eq,
      ← state_factor_trace (γ := v) rfl,← state_factor_trace (γ := u) rfl]
    simp only [ρ,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul]
  refine ⟨y,state_factor_norm state eq,?_,?_,pairs⟩
  · rw [← op_square,← eq]
    apply (opNorm_add_le _ _).trans_eq
    rw [opNorm_real_smul,opNorm_real_smul,abs_of_nonneg dm,abs_of_nonneg dp,
      op_square,op_square]
  · intro A
    have h := congrArg Complex.re (pairs (Aᴴ*A))
    simpa only [Matrix.mul_assoc,← pair_adj,pair_self,Complex.add_re,Complex.smul_re,
      smul_eq_mul,Complex.ofReal_re] using h

private theorem mix_density {G : Type} [Fintype G] (μ : Law G)
    (W : G → Matrix I I ℂ) :
    mix μ W * (mix μ W)ᴴ = avg μ (fun g => W g*(W g)ᴴ) := by
  ext i j
  have e : (avg μ (fun g => W g*(W g)ᴴ)) i j =
      cx μ (fun g => (W g*(W g)ᴴ) i j) := by
    simp only [avg,cx,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
  rw [e,cx_all]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,mix,of_apply,
    Complex.star_def,map_mul,Complex.conj_ofReal,Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => ?_
  have sq : (√(μ.mass g) : ℂ)^2 = (μ.mass g : ℂ) := by
    rw [← Complex.ofReal_pow,sq_sqrt (μ.mass_nonneg _)]
  rw [← sq]
  ring

variable {G : Type} [Group G] [Fintype G] [DecidableEq I]
  {M : G → Matrix I I ℂ} {Ω : Finset G} {ε b : ℝ}

theorem Model.average (h : Model Ω ε b M) (unit : v.frobeniusNorm = 1)
    (cost : v.opNorm^2 ≤ b) (μ : Law G) (sub : μ.support ⊆ Ω) :
    ∃ y : Matrix I I ℂ, y.frobeniusNorm = 1 ∧ y.opNorm^2 ≤ v.opNorm^2 ∧
      ∀ x ∈ Ω, (∀ g ∈ μ.support, g⁻¹*x ∈ Ω ∧ g⁻¹*x*g ∈ Ω) →
      ‖coefficient M (y*yᴴ) x - cx μ (fun g => coefficient M (v*vᴴ) (g⁻¹*x*g))‖ ≤
      2*ε := by
  have state := density (h.laws.translate_unit sub unit)
  obtain ⟨y,eq⟩ := state_factor state
  refine ⟨y,state_factor_norm state eq,?_,?_⟩
  · rw [← op_square,← eq,translated,mix_density,avg]
    refine opNorm_sum_smul_le (fun g _ => μ.mass_nonneg g)
      (μ.sum_mass_of_subset (fun _ hg => hg)) ?_
    intro g hg
    rw [op_square,opNorm_unitary_mul (h.laws.unitary _ (sub hg))]
  · intro x hx prod
    rw [← eq,translated_pair]
    apply cx_delta
    intro g hg
    obtain ⟨hd,hc⟩ := prod g hg
    have mem := sub hg
    have mid := h.act_error (h.laws.inv _ mem) hx hd
      ((h.laws.act mem v).trans unit).le
      (by rw [opNorm_unitary_mul (h.laws.unitary _ mem)]; exact cost)
    rw [state_pair,pair_adj,← pair_sub,← h.laws.adjoint _ mem]
    apply (pair_le _ _).trans
    rw [unit,one_mul,frobeniusNorm_sub_comm,two_mul]
    exact (frobeniusNorm_sub_le_add_sub _ _ _).trans
      (add_le_add (h.act_error hd mem hc unit.le cost) mid)

end BabaiDiameter.LogLog.Screen
