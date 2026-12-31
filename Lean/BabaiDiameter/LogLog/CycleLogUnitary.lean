import BabaiDiameter.LogLog.QuantumVectors

/-! A finite-period unitary is diagonalized by splitting it into two
commuting Hermitian parts. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace Cycle

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {A V : Matrix I I ℂ} {z : I → ℂ}

theorem diagonalize (uni : A ∈ unitaryGroup I ℂ) :
    ∃ V ∈ unitaryGroup I ℂ, ∃ z : I → ℂ, Vᴴ*A*V = diagonal z := by
  let H := A+Aᴴ
  let K := Complex.I • (Aᴴ-A)
  have hh : H.IsHermitian := by
    unfold H
    rw [Matrix.IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  have hk : K.IsHermitian := by
    unfold K
    rw [Matrix.IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_I,
      conjTranspose_sub,conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]
  have aa : A*Aᴴ = 1 := mem_unitaryGroup_iff.mp uni
  have bb : Aᴴ*A = 1 := mem_unitaryGroup_iff'.mp uni
  have commute : H*K = K*H := by
    unfold H K
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.add_mul,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_add,aa,bb]
    congr 1
    abel
  let F : Bool → Matrix I I ℂ := fun b => if b then H else K
  have herm (b : Bool) : (F b).IsHermitian := by cases b; exact hk; exact hh
  have com (b c : Bool) : F b*F c = F c*F b := by
    cases b <;> cases c
    · rfl
    · exact commute.symm
    · exact commute
    rfl
  obtain ⟨V,hv,d,t⟩ := exists_simultaneous_diagonalization herm com
  have eq : A = (1/2:ℂ) • (H+Complex.I • K) := by
    unfold H K
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,neg_sub,sub_eq_add_neg,add_add_add_comm,
      add_neg_cancel,add_zero,← two_smul ℂ,smul_smul]
    norm_num
  have h : Vᴴ*H*V = diagonal (fun i => (d true i : ℂ)) := (t true).conj_eq
  have k : Vᴴ*K*V = diagonal (fun i => (d false i : ℂ)) := (t false).conj_eq
  refine ⟨V,hv,(1/2:ℂ) • (fun i => (d true i:ℂ)+Complex.I*(d false i:ℂ)),?_⟩
  rw [eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,h,k,← diagonal_smul Complex.I,diagonal_add,
    ← diagonal_smul]
  rfl

theorem powers (hv : V ∈ unitaryGroup I ℂ) (diag : Vᴴ*A*V = diagonal z) (i : ℕ) :
    Vᴴ*A^i*V = diagonal (fun j => z j^i) := by
  have l : Vᴴ*V = 1 := mem_unitaryGroup_iff'.mp hv
  have r : V*Vᴴ = 1 := mem_unitaryGroup_iff.mp hv
  induction i with
  | zero => simp [l]
  | succ i ih =>
    have e : Vᴴ*A^i*V*(Vᴴ*A*V) = Vᴴ*A^(i+1)*V := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ V Vᴴ,r,Matrix.mul_one,
        Matrix.mul_assoc Vᴴ (A^i),pow_succ]
    rw [← e,diag,ih,diagonal_mul_diagonal]
    simp only [pow_succ]

theorem roots (hv : V ∈ unitaryGroup I ℂ) (diag : Vᴴ*A*V = diagonal z)
    {m : ℕ} (period : A^m = 1) (i : I) : z i^m = 1 := by
  have h := congrFun₂ (powers hv diag m) i i
  have l : Vᴴ*V = 1 := mem_unitaryGroup_iff'.mp hv
  rw [period,Matrix.mul_one,l,one_apply_eq,diagonal_apply_eq] at h
  exact h.symm

theorem polynomial (hv : V ∈ unitaryGroup I ℂ) (diag : Vᴴ*A*V = diagonal z)
    {m : ℕ} (c : ℕ → ℂ) {y : I → ℝ}
    (eval : ∀ j, (∑ i ∈ range m, c i*z j^i) = (y j:ℂ)) :
    (∑ i ∈ range m, c i • A^i).IsDiagonalization V y := by
  let C := ∑ i ∈ range m, c i • A^i
  have e : Vᴴ*C*V = diagonal (fun i => (y i:ℂ)) := by
    simp only [C,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,powers hv diag]
    ext i j
    by_cases ij : i = j
    · subst j
      simpa only [Matrix.sum_apply,Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul]
        using eval i
    simp [Matrix.sum_apply,ij]
  have r : V*Vᴴ = 1 := mem_unitaryGroup_iff.mp hv
  refine ⟨hv,?_⟩
  change C = V*diagonal (fun i => (y i:ℂ))*Vᴴ
  rw [← e,← Matrix.mul_assoc,← Matrix.mul_assoc,r,Matrix.one_mul,Matrix.mul_assoc,r,Matrix.mul_one]

end Cycle
end BabaiDiameter.LogLog.Quantum
