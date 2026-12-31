import BabaiDiameter.LogLog.DepthSquareAction

/-! The positive square root of the average of the rank-one operators
gives the new invariant weight. Its cost is the average commutator cost. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth.Square
open Real Matrix Quantum
open scoped ComplexOrder MatrixOrder commutatorElement

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] (v : Z → I → ℂ)

private def density : Matrix I I ℂ :=
  (Fintype.card Z:ℝ)⁻¹ • ∑ z, vecMulVec (v z) (star (v z))

omit [Fintype I] [DecidableEq I] in
private theorem positive : (density v).PosSemidef := by
  apply PosSemidef.smul _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact posSemidef_sum _ fun i _ => posSemidef_vecMulVec_self_star (v i)

private theorem fixed {U : Matrix I I ℂ} (u : U ∈ unitaryGroup I ℂ)
    (e : Equiv.Perm Z) (shift : ∀ z, U *ᵥ v z = v (e z)) :
    (density v).sqrt * U = U * (density v).sqrt := by
  have id : Uᴴ * U = 1 := u.1
  have same : U * density v * Uᴴ = density v := by
    rw [density,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
    congr 1
    apply Fintype.sum_equiv e
    intro z
    rw [outer_conj,shift]
  have root : (density v).sqrt = U * (density v).sqrt * Uᴴ := by
    apply ((posSemidef_sqrt (density v)).mul_mul_conjTranspose_same U).sqrt_eq_of_mul_self_eq
    rw [Matrix.mul_assoc _ Uᴴ,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ U,id,Matrix.one_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc (density v).sqrt,(positive v).sqrt_mul_self]
    rwa [← Matrix.mul_assoc]
  exact (congrArg (fun B => B*U) root).trans (by rw [Matrix.mul_assoc _ Uᴴ,id,Matrix.mul_one])

private theorem moment (T : Matrix I I ℂ) :
    (T * (density v).sqrt).frobeniusNorm^2 =
      (Fintype.card Z:ℝ)⁻¹ * ∑ z,
        (vecMulVec (T *ᵥ v z) (star (T *ᵥ v z))).trace.re := by
  rw [frobeniusNorm_sq_eq_re_trace,RCLike.re_to_complex,trace_mul_comm,conjTranspose_mul,
    (posSemidef_sqrt (density v)).isHermitian.eq,Matrix.mul_assoc,
    ← Matrix.mul_assoc (density v).sqrt,(positive v).sqrt_mul_self,← Matrix.mul_assoc]
  rw [density,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,trace_smul,
    Complex.smul_re,smul_eq_mul,trace_sum,Complex.re_sum]
  simp only [outer_conj]

theorem build {G : Type} [Group G] (a : Meter G) (L : Subgroup G) [L.Normal] [Fintype L] :
    ∃ b : Meter G, b.dim = a.dim^2 ∧
      ∀ x, b.cost x = (Fintype.card L:ℝ)⁻¹ * ∑ z : L, a.cost ⁅x,z.val⁆ := by
  let f (z : L) := flat (orbit a z.val)
  let B := (density f).sqrt
  have norm : B.frobeniusNorm^2 = 1 := by
    have eq := moment f 1
    have pos : (Fintype.card L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simpa only [Matrix.one_mul,Matrix.one_mulVec,f,flat_trace,orbit_norm,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ pos] using eq
  have inv (x : G) : B * (action a).rep x = (action a).rep x * B := by
    apply fixed f ((action a).unitary x) (MulAut.conjNormal (H:=L) x).toEquiv
    intro z
    exact conjugate a x z.val
  let b : Meter G := ⟨a.I × a.I,action a,B,norm,inv⟩
  refine ⟨b,?_,?_⟩
  · change Fintype.card (a.I × a.I) = (Fintype.card a.I)^2
    rw [Fintype.card_prod,sq]
  intro x
  change (((action a).rep x-1)*B).frobeniusNorm^2 = _
  rw [show B = (density f).sqrt from rfl,moment]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [sub_mulVec,one_mulVec]
  unfold f
  rw [conjugate,show flat (orbit a (x*z.val*x⁻¹)) - flat (orbit a z.val) =
    flat (orbit a (x*z.val*x⁻¹) - orbit a z.val) from rfl,flat_trace,comm_norm]

end BabaiDiameter.LogLog.Depth.Square
