import BabaiDiameter.LogLog.Approx

/-! Orthogonal sums and repeated copies of local models. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Matrix
open scoped Kronecker
variable {G I I' J J' K L : Type} [Group G]

def stack (A : Matrix I J ℂ) (B : Matrix I' J' ℂ) : Matrix (I ⊕ I') (J ⊕ J') ℂ :=
  fromBlocks A 0 0 B

def copies (n : ℕ) (A : Matrix I J ℂ) := A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)

namespace stack

theorem sub (A C : Matrix I J ℂ) (B D : Matrix I' J' ℂ) :
    stack A B - stack C D = stack (A-C) (B-D) := by
  ext i j
  cases i <;> cases j <;> simp [stack]

theorem star (A : Matrix I J ℂ) (B : Matrix I' J' ℂ) :
    (stack A B)ᴴ = stack Aᴴ Bᴴ := by simp [stack,fromBlocks_conjTranspose]

theorem mul [Fintype K] [Fintype L] (A : Matrix I K ℂ) (B : Matrix I' L ℂ)
    (C : Matrix K J ℂ) (D : Matrix L J' ℂ) :
    stack A B * stack C D = stack (A*C) (B*D) := by
  simp [stack,fromBlocks_multiply]

theorem op [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
    (A : Matrix I J ℂ) (B : Matrix I' J' ℂ) :
    (stack A B).opNorm = max A.opNorm B.opNorm := opNorm_fromBlocks_zero A B

theorem id [DecidableEq I] [DecidableEq J] :
    stack (1 : Matrix I I ℂ) (1 : Matrix J J ℂ) = 1 := fromBlocks_one

theorem tr [Fintype I] [Fintype J] (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (stack A B).trace = A.trace + B.trace := by
  simp [Matrix.trace,Fintype.sum_sum_type,stack]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {Ω : Finset G} {M : G → Matrix I I ℂ} {N : G → Matrix J J ℂ} {ε δ : ℝ}

theorem unit {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (a : A ∈ unitaryGroup I ℂ) (b : B ∈ unitaryGroup J ℂ) :
    stack A B ∈ unitaryGroup (I ⊕ J) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose,star,mul,show A*Aᴴ = 1 from a.2,
    show B*Bᴴ = 1 from b.2,id]

theorem model (a : LocalModel Ω ε M) (b : LocalModel Ω ε N) :
    LocalModel Ω ε (fun x => stack (M x) (N x)) := by
  refine ⟨a.dimension.map Sum.inl,a.nonneg,a.one,a.inv,
    fun x h => unit (a.unitary _ h) (b.unitary _ h),?_,?_,?_⟩
  · rw [a.identity,b.identity,id]
  · intro x hx
    rw [star,a.adjoint x hx,b.adjoint x hx]
  intro x hx y hy hxy
  rw [mul,sub,op]
  exact max_le (a.approx _ hx _ hy hxy) (b.approx _ hx _ hy hxy)

theorem separated (a : Separated Ω δ M) (N : G → Matrix J J ℂ) :
    Separated Ω δ (fun x => stack (M x) (N x)) := by
  intro x hx ne z hz
  rw [← id,stack,fromBlocks_smul,smul_zero,smul_zero]
  change δ ≤ (stack (M x) (N x) - stack (z • (1:Matrix I I ℂ)) (z • (1:Matrix J J ℂ))).opNorm
  rw [sub,op]
  exact le_max_of_le_left (a x hx ne z hz)

def action (A : UnitaryAction G I) (B : UnitaryAction G J) : UnitaryAction G (I ⊕ J) where
  rep := {
    toFun := fun x => stack (A.rep x) (B.rep x)
    map_one' := by rw [map_one,map_one,id]
    map_mul' := fun x y => by rw [map_mul,map_mul,mul] }
  unitary x := unit (A.unitary _) (B.unitary _)

theorem lifted (a : Lifted Ω δ M) (b : Lifted Ω δ N) :
    Lifted Ω δ (fun x => stack (M x) (N x)) := by
  obtain ⟨K,f,d,A,W,i,l⟩ := a
  obtain ⟨L,h,j,B,T,t,b⟩ := b
  refine ⟨K ⊕ L,inferInstance,inferInstance,action A B,stack W T,?_,?_⟩
  · rw [star,mul,i,t,id]
  intro x hx
  rw [show (action A B).rep x = stack (A.rep x) (B.rep x) from rfl]
  rw [mul,mul,sub,op]
  exact max_le (l x hx) (b x hx)

end stack

namespace copies

theorem id [DecidableEq I] (n : ℕ) : copies n (1 : Matrix I I ℂ) = 1 := one_kronecker_one

theorem star (n : ℕ) (A : Matrix I J ℂ) : (copies n A)ᴴ = copies n Aᴴ := by
  rw [copies,conjTranspose_kronecker,conjTranspose_one]; rfl

theorem mul [Fintype K] (n : ℕ) (A : Matrix I K ℂ) (B : Matrix K J ℂ) :
    copies n A * copies n B = copies n (A*B) := by
  unfold copies
  rw [← mul_kronecker_mul,Matrix.one_mul]

theorem sub (n : ℕ) (A B : Matrix I J ℂ) : copies n A - copies n B = copies n (A-B) := by
  ext i j
  simp [copies,kroneckerMap,sub_mul]

theorem op [Fintype I] [Fintype J] (n : ℕ) (A : Matrix I J ℂ) :
    (copies n A).opNorm ≤ A.opNorm := opNorm_kronecker_one_le _

theorem tr [Fintype I] (n : ℕ) (A : Matrix I I ℂ) :
    (copies n A).trace = A.trace*n := by rw [copies,trace_kronecker,trace_one,Fintype.card_fin]

variable [Fintype I] [DecidableEq I] {Ω : Finset G} {M : G → Matrix I I ℂ} {ε δ : ℝ}

theorem unit (n : ℕ) {A : Matrix I I ℂ} (a : A ∈ unitaryGroup I ℂ) :
    copies n A ∈ unitaryGroup (I × Fin n) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose,star,mul,show A*Aᴴ = 1 from a.2,id]

theorem model {n : ℕ} (hn : 0 < n) (a : LocalModel Ω ε M) :
    LocalModel Ω ε (fun x => copies n (M x)) := by
  have : Nonempty I := a.dimension
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ⟨inferInstance,a.nonneg,a.one,a.inv,fun x h => unit n (a.unitary _ h),?_,?_,?_⟩
  · rw [a.identity,id]
  · intro x hx
    rw [star,a.adjoint x hx]
  intro x hx y hy hxy
  rw [mul,sub]
  exact (op _ _).trans (a.approx _ hx _ hy hxy)

def action (n : ℕ) (A : UnitaryAction G I) : UnitaryAction G (I × Fin n) where
  rep := {
    toFun := fun x => copies n (A.rep x)
    map_one' := by rw [map_one,id]
    map_mul' := fun x y => by rw [map_mul,mul] }
  unitary x := unit n (A.unitary _)

theorem lifted (n : ℕ) (a : Lifted Ω δ M) :
    Lifted Ω δ (fun x => copies n (M x)) := by
  obtain ⟨K,f,d,A,W,i,l⟩ := a
  refine ⟨K × Fin n,inferInstance,inferInstance,action n A,copies n W,?_,?_⟩
  · rw [star,mul,i,id]
  intro x hx
  rw [show (action n A).rep x = copies n (A.rep x) from rfl,mul,mul,sub]
  exact (op _ _).trans (l x hx)

end copies
end BabaiDiameter.LogLog
