import BabaiDiameter.LogLog.QuantumInvariantSmall

/-! Adjoining a trivial coordinate converts a displacement lower bound
into an absolute coefficient bound without increasing leakage. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Stationary

variable {d T δ : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E σ U : Matrix ι ι ℂ}

def pair (X : Matrix ι ι ℂ) (Y : Matrix Unit Unit ℂ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ := fromBlocks X 0 0 Y

omit [Fintype ι] in
theorem pair_one : pair (1 : Matrix ι ι ℂ) 1 = 1 := fromBlocks_one

omit [Fintype ι] [DecidableEq ι] in
theorem pair_star (X : Matrix ι ι ℂ) (Y : Matrix Unit Unit ℂ) :
    (pair X Y)ᴴ = pair Xᴴ Yᴴ := by
  simp [pair,fromBlocks_conjTranspose]

omit [Fintype ι] [DecidableEq ι] in
theorem pair_sub (X X' : Matrix ι ι ℂ) (Y Y' : Matrix Unit Unit ℂ) :
    pair X Y-pair X' Y' = pair (X-X') (Y-Y') := by
  ext i j
  cases i <;> cases j <;> simp [pair]

omit [DecidableEq ι] in
theorem pair_mul (X X' : Matrix ι ι ℂ) (Y Y' : Matrix Unit Unit ℂ) :
    pair X Y*pair X' Y' = pair (X*X') (Y*Y') := by
  simp [pair,fromBlocks_multiply]

omit [DecidableEq ι] in
theorem pair_trace (X : Matrix ι ι ℂ) (Y : Matrix Unit Unit ℂ) :
    trace (pair X Y) = trace X + trace Y := by
  simp [pair,Matrix.trace,Fintype.sum_sum_type]

theorem pad_unitary (hu : U ∈ unitaryGroup ι ℂ) :
    pair U 1 ∈ unitaryGroup (ι ⊕ Unit) ℂ := by
  have h : U*Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  apply mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose,pair_star,pair_mul,h,conjTranspose_one,Matrix.one_mul,pair_one]

def padHom {G : Type} [Group G] (U : G →* Matrix ι ι ℂ) :
    G →* Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ where
  toFun x := pair (U x) 1
  map_one' := by rw [map_one,pair_one]
  map_mul' x y := by rw [map_mul,pair_mul,Matrix.one_mul]

theorem pad_projection (proj : IsStarProjection E) (rank : (E.rank:ℝ) ≤ d) (dp : 1 ≤ d) :
    IsStarProjection (pair E 1) ∧ ((pair E 1).rank:ℝ) ≤ 2*d := by
  have p : IsStarProjection (pair E 1) := by
    constructor
    · change pair E 1*pair E 1 = pair E 1
      rw [pair_mul,proj.mul_self,Matrix.one_mul]
    change (pair E 1)ᴴ = pair E 1
    rw [pair_star,proj.isHermitian.eq,conjTranspose_one]
  refine ⟨p,?_⟩
  rw [← Complex.natCast_re,← p.trace_eq_rank,pair_trace,proj.trace_eq_rank,
    Complex.add_re,Complex.natCast_re,Matrix.trace_one,Fintype.card_unit,Nat.cast_one,
    Complex.one_re]
  linarith only [rank,dp]

def padState (σ : Matrix ι ι ℂ) := (1/2:ℝ) • pair σ 1

theorem pad_state (st : State σ) : State (padState σ) := by
  have pos := posSemidef_self_mul_conjTranspose (pair σ.sqrt 1)
  rw [pair_star,pair_mul,conjTranspose_sqrt,conjTranspose_one,Matrix.one_mul,
    st.1.sqrt_mul_self] at pos
  refine ⟨pos.smul (by norm_num : (0:ℝ) ≤ 1/2),?_⟩
  rw [padState,trace_smul,pair_trace,st.2,Matrix.trace_one,Fintype.card_unit,
    Nat.cast_one,Complex.real_smul]
  norm_num

omit [DecidableEq ι] in
theorem pad_support (supp : E*σ = σ) : pair E 1 * padState σ = padState σ := by
  rw [padState,Matrix.mul_smul,pair_mul,supp,Matrix.one_mul]

theorem pad_leak (st : State σ) (E U : Matrix ι ι ℂ) :
    ((1-pair E 1)*pair U 1*CFC.sqrt (padState σ)).frobeniusNorm ≤
    ((1-E)*U*CFC.sqrt σ).frobeniusNorm := by
  apply le_of_sq_le_sq _ (frobeniusNorm_nonneg _)
  rw [weighted_sq (pad_state st),← pair_one (ι:=ι),pair_sub,sub_self,pair_mul,
    Matrix.zero_mul,pair_star,conjTranspose_zero,pair_mul,Matrix.zero_mul,padState,
    Matrix.smul_mul,pair_mul,Matrix.mul_zero,trace_smul,pair_trace,trace_zero,
    add_zero,Complex.smul_re,smul_eq_mul,← weighted_sq st]
  linarith only [sq_nonneg (((1-E)*U*CFC.sqrt σ).frobeniusNorm)]

theorem pad_coeff (st : State σ) (hu : U ∈ unitaryGroup ι ℂ)
    (gap : 0 ≤ δ) (small : δ ≤ 1) (move : δ ≤ ((U-1)*CFC.sqrt σ).frobeniusNorm) :
    ‖trace (padState σ*pair U 1)‖ ≤ 1-δ^2/8 := by
  have h := pow_le_pow_left₀ gap move 2
  rw [move_sq st hu] at h
  have co := pow_le_pow_left₀ (norm_nonneg _) (coeff st hu) 2
  have dsq := pow_le_pow_left₀ gap small 2
  apply le_of_sq_le_sq _ (by linarith only [dsq])
  rw [padState,Matrix.smul_mul,pair_mul,Matrix.one_mul,trace_smul,pair_trace,
    Matrix.trace_one,Fintype.card_unit,Nat.cast_one,Complex.real_smul,norm_mul,
    Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_pow,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_one,
    map_one,mul_one,Complex.normSq_eq_norm_sq]
  linarith only [h,co,sq_nonneg (δ^2)]

end Stationary
end BabaiDiameter.LogLog.Quantum
