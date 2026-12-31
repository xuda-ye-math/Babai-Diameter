import BabaiDiameter.LogLog.QuantumSupplyOrdered

/-! The first threshold of the rounding grid lies between 1/(2r)
and 1/r. Its gap controls the commutator in operator norm. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Difference
variable {I : Type} [Fintype I] [DecidableEq I] {P : ℝ} {r : ℕ}
  {A B E U : Matrix I I ℂ}

theorem trace_control (A : Matrix I I ℂ) :
    A.traceNorm ≤ (Fintype.card I:ℝ)*A.opNorm := by
  have t := traceNorm_mul_le_mul_opNorm (1 : Matrix I I ℂ) A
  have one : (1 : Matrix I I ℂ).PosSemidef := nonneg_iff_posSemidef.mp zero_le_one
  rwa [Matrix.one_mul,one.traceNorm_eq,RCLike.re_to_complex,Matrix.trace_one,
    Complex.natCast_re] at t

theorem rotate (u : U ∈ unitaryGroup I ℂ) (comm : (A*U-U*A).opNorm ≤ 1/P^9) :
    (U*A*Uᴴ-A).traceNorm ≤ (Fintype.card I:ℝ)*(1/P^9) := by
  apply (trace_control _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← opNorm_mul_unitary _ u,Matrix.sub_mul,Matrix.mul_assoc (U*A),
    show Uᴴ * U = 1 from mem_unitaryGroup_iff'.mp u,Matrix.mul_one,opNorm_sub_comm]
  exact comm

theorem tolerance {d : ℝ} (large : 10^10 ≤ P) (nn : 0 ≤ d) (dim : d ≤ P) (hi : (r:ℝ) ≤ P) :
    20*((2*r:ℕ):ℝ)*d*(d*(1/P^9)) ≤ 1/P^2 := by
  have p : 1 ≤ P := by linarith only [large]
  have pp := zero_lt_one.trans_le p
  have c : 40 ≤ P^4 := (by linarith only [large] : 40 ≤ P).trans
    (le_self_pow₀ p (by decide))
  have v : 40*r*d*d ≤ P^7 := by
    rw [show (7:ℕ) = 4+1+1+1 by decide,pow_succ,pow_succ,pow_succ]
    gcongr
  push_cast
  field_simp
  linarith only [v]

variable [Nonempty I]

theorem choose (large : 10^10 ≤ P) (dim : (Fintype.card I:ℝ) ≤ P)
    (lo : 10 ≤ r) (hi : (r:ℝ) ≤ P) (state : State A) :
    ∃ E : Matrix I I ℂ, IsStarProjection E ∧ E.rank ≤ 2*r ∧
      ((1-E)*A*(1-E)).opNorm ≤ 1/(r:ℝ) ∧
      ∀ U : Matrix I I ℂ, U ∈ unitaryGroup I ℂ → (A*U-U*A).opNorm ≤ 1/P^9 →
        (E*U-U*E).opNorm ≤ 1/P^2 := by
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have bp : 0 < 2*r := by omega
  let j : Fin (2*r) := ⟨0,bp⟩
  obtain ⟨t,grid,gap⟩ := rounding_grid state.1.isHermitian.eigenvalues bp
  have bounds := grid j
  simp only [j,Nat.cast_zero,zero_add,Nat.cast_mul,Nat.cast_ofNat] at bounds
  have tp : 0 < t j := pos_of_mul_pos_right (zero_lt_one.trans_le bounds.1) (by positivity)
  let E := spectralCut A (t j)
  refine ⟨E,cut_projection state.1.isHermitian _,?_,?_,?_⟩
  · have cnt := cut_count state.1 (t j)
    rw [state.re] at cnt
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_iff_left₀ tp).mp (cnt.trans bounds.1)
  · apply (cut_complement state.1 tp.le).trans
    exact (le_div_iff₀ rp).mpr (by linarith only [bounds.2])
  intro M hu comm
  apply (rounded_comm state.1.isHermitian bp (gap j) hu).trans
  exact (mul_le_mul_of_nonneg_left (rotate hu comm) (by positivity)).trans
    (tolerance large (Nat.cast_nonneg _) dim hi)

omit [Nonempty I] in
theorem split (state : State A) (star : B.IsHermitian) (op : B.opNorm ≤ 1)
    (proj : IsStarProjection E) (low : ((1-E)*A*(1-E)).opNorm ≤ 1/(r:ℝ))
    (high : (B*E).opNorm ≤ 1/(r:ℝ)) : (B*A*B).opNorm ≤ 4/(r:ℝ) := by
  have a := (opNorm_le_traceNorm _).trans_eq state.traceNorm_eq
  have adj : (E*B).opNorm ≤ 1/(r:ℝ) := by
    rw [← opNorm_conjTranspose,conjTranspose_mul,star.eq,proj.conjTranspose_eq]
    exact high
  have left := (opNorm_mul_le_left (B*E*A) op).trans
    ((opNorm_mul_le_left _ a).trans high)
  have right := (opNorm_mul_le_right
    (opNorm_mul_le_one (opNorm_mul_le_one op proj.one_sub.opNorm_le_one) a) _).trans adj
  have middle := (opNorm_mul_le_left (B*((1-E)*A*(1-E))) op).trans
    ((opNorm_mul_le_right op _).trans low)
  have eq : B*A*B = B*E*A*B + B*(1-E)*A*(E*B) + B*((1-E)*A*(1-E))*B := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    abel
  rw [eq]
  apply (opNorm_add_le _ _).trans
  apply (add_le_add ((opNorm_add_le _ _).trans (add_le_add left right)) middle).trans
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

end Difference

theorem difference_cut {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {P : ℝ} (large : 10^10 ≤ P) (dim : (Fintype.card I:ℝ) ≤ P)
    {r : ℕ} (lo : 10 ≤ r) (hi : (r:ℝ) ≤ P)
    (S : Finset Z) (U : Z → Matrix I I ℂ) (unit : ∀ z ∈ S, U z ∈ unitaryGroup I ℂ)
    (B : Matrix I I ℂ) (star : B.IsHermitian) (op : B.opNorm ≤ 1)
    (root : ∀ E : Matrix I I ℂ, IsStarProjection E → E.rank ≤ 2*r →
      (∀ z ∈ S, (E*U z-U z*E).opNorm ≤ 1/P^2) → (B*E).opNorm ≤ 1/(r:ℝ))
    (A : Matrix I I ℂ) (state : State A) (comm : ∀ z ∈ S, (A*U z-U z*A).opNorm ≤ 1/P^9) :
    (B*A*B).opNorm ≤ 4/(r:ℝ) := by
  obtain ⟨E,proj,rank,low,test⟩ := Difference.choose large dim lo hi state
  exact Difference.split state star op proj low (root E proj rank
    (fun z hz => test _ (unit z hz) (comm z hz)))

end BabaiDiameter.LogLog.Quantum
