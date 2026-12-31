import BabaiDiameter.LogLog.QuantumChoi

/-! A channel realizing an arbitrary fixed state with maximally mixed
second marginal. The Kraus index is a coordinate of a purification. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]

private def factor (X : Matrix (κ × ι) (κ × ι) ℂ) (z : κ × ι) :
    Matrix (κ × ι) (ι × ι) ℂ := Matrix.of fun r c =>
  if r.2 = c.1 then (Real.sqrt (Fintype.card ι):ℂ) * X (r.1,c.2) z else 0

omit [Nonempty ι] [Fintype κ] [DecidableEq κ] in
private theorem factor_ket (X : Matrix (κ × ι) (κ × ι) ℂ) (z : κ × ι) (U : Matrix ι ι ℂ)
    (p : (Real.sqrt (Fintype.card ι):ℂ) ≠ 0) (a : κ) (i : ι) :
    (factor X z *ᵥ ket U) (a,i) = ∑ j, U i j * X (a,j) z := by
  rw [mulVec_apply,dotProduct,Fintype.sum_prod_type]
  simp only [factor,ket,Matrix.row_apply,of_apply,ite_mul,zero_mul,
    ← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm,mul_inv_cancel₀ p,one_mul,mul_comm]

private theorem apply_factor (X : Matrix (κ × ι) (κ × ι) ℂ) (z : κ × ι)
    (U : Matrix ι ι ℂ) :
    factor X z *ᵥ ket U = (((1:Matrix κ κ ℂ) ⊗ₖ U) * X).col z := by
  have p : (Real.sqrt (Fintype.card ι):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  funext ⟨a,i⟩
  rw [factor_ket X z U p,Matrix.col_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    ← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

omit [Nonempty ι] [DecidableEq κ] in
private theorem factor_pair (X : Matrix (κ × ι) (κ × ι) ℂ) (z : κ × ι) (p q r t : ι) :
    ((factor X z)ᴴ * factor X z) (p,q) (r,t) =
      if p = r then (Fintype.card ι:ℂ) * ∑ a, X (a,t) z * star (X (a,q) z) else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases eq : p = r
  · subst r
    rw [ite_eq_left rfl,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [conjTranspose_apply,factor,of_apply,apply_ite star,star_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,star_mul',Complex.star_def,Complex.conj_ofReal]
    rw [mul_mul_mul_comm,sqrt_card,mul_comm ((starRingEnd ℂ) _)]
  · rw [ite_eq_right eq]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => ?_
    rw [conjTranspose_apply,factor,of_apply,of_apply]
    by_cases ip : i = p
    · simp only [ip,ite_eq_right eq,mul_zero]
    · simp only [ite_eq_right ip,star_zero,zero_mul]

omit [DecidableEq κ] in
private theorem factors_complete (X : Matrix (κ × ι) (κ × ι) ℂ)
    (h : ∀ i j, ∑ a, (X*Xᴴ) (a,i) (a,j) =
      ((Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) i j) :
    ∑ z, (factor X z)ᴴ * factor X z = 1 := by
  ext ⟨p,q⟩ ⟨r,t⟩
  rw [Matrix.sum_apply]
  by_cases eq : p = r
  · subst r
    simp only [factor_pair,ite_true,← Finset.mul_sum]
    rw [Finset.sum_comm]
    have v := h t q
    simp only [Matrix.mul_apply,conjTranspose_apply] at v
    rw [v,Matrix.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀
      (show (Fintype.card ι:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),one_mul]
    simp [Matrix.one_apply,eq_comm]
  · simp [factor_pair,eq]

theorem marginal {Ω : Matrix (κ × ι) (κ × ι) ℂ} (hΩ : State Ω)
    (marg : ∀ i j, ∑ a, Ω (a,i) (a,j) = ((Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) i j) :
    ∃ K : (κ × ι) → Matrix (κ × ι) (ι × ι) ℂ, (∑ z, (K z)ᴴ * K z = 1) ∧
      ∀ U ∈ unitaryGroup ι ℂ, channel K (pure U) =
        ((1:Matrix κ κ ℂ) ⊗ₖ U) * Ω * ((1:Matrix κ κ ℂ) ⊗ₖ U)ᴴ := by
  obtain ⟨Y,e⟩ := hΩ.1.exists_eq_conjTranspose_mul_self
  let X := Yᴴ
  have ex : Ω = X*Xᴴ := by unfold X; rw [conjTranspose_conjTranspose,e]
  rw [ex] at marg ⊢
  refine ⟨factor X,factors_complete X marg,?_⟩
  intro U _
  let V := (1:Matrix κ κ ℂ) ⊗ₖ U
  have id : V * (X * Xᴴ) * Vᴴ = (V * X) * (V * X)ᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  change _ = V * (X * Xᴴ) * Vᴴ
  rw [id]
  ext i j
  simp only [channel,pure,Matrix.sum_apply,outer_conj,apply_factor,vecMulVec_apply,
    Pi.star_apply,Matrix.col_apply]
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun z _ => by rw [conjTranspose_apply]

end BabaiDiameter.LogLog.Quantum
