import BabaiDiameter.Diagonal.Relabel

/-! Assembly of diagonalizations on orthogonal summands. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

def join (A : Matrix I I ℂ) (B : Matrix J J ℂ) := fromBlocks A 0 0 B

omit [DecidableEq I] [DecidableEq J] in
theorem join_mul (A C : Matrix I I ℂ) (B D : Matrix J J ℂ) :
    join A B * join C D = join (A*C) (B*D) := by
  simp only [join,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem join_sub (A C : Matrix I I ℂ) (B D : Matrix J J ℂ) :
    join A B - join C D = join (A-C) (B-D) := by
  ext (i|i) (j|j) <;> simp [join]

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem join_adj (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (join A B)ᴴ = join Aᴴ Bᴴ := by
  simp only [join,fromBlocks_conjTranspose,conjTranspose_zero]

theorem join_unit {A : Matrix I I ℂ} {B : Matrix J J ℂ} (u : A ∈ unitaryGroup I ℂ)
    (v : B ∈ unitaryGroup J ℂ) : join A B ∈ unitaryGroup (I ⊕ J) ℂ := by
  have a : Aᴴ*A = 1 := u.1
  have b : Bᴴ*B = 1 := v.1
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose,join_adj,join_mul,a,b,join,fromBlocks_one]

omit [DecidableEq I] [DecidableEq J] in
theorem join_dist {A C : Matrix I I ℂ} {B D : Matrix J J ℂ}
    (h : (A-C).opNorm ≤ ε) (k : (B-D).opNorm ≤ ε) :
    (join A B - join C D).opNorm ≤ ε := by
  rw [join_sub,join,opNorm_fromBlocks_zero]
  exact max_le h k

theorem glue {f : α → Matrix I I ℂ} {g : α → Matrix J J ℂ}
    (h : Approx f ε) (k : Approx g ε) :
    Approx (fun x => join (f x) (g x)) ε := by
  obtain ⟨U,u,d,t,s⟩ := h
  obtain ⟨V,v,e,r,q⟩ := k
  refine ⟨_,join_unit u v,fun x => Sum.elim (d x) (e x),fun x i => ?_,fun x => ?_⟩
  · cases i with
    | inl i => exact t x i
    | inr j => exact r x j
  · have p : diagonal (Sum.elim (d x) (e x)) = join (diagonal (d x)) (diagonal (e x)) :=
      (fromBlocks_diagonal _ _).symm
    rw [coord,join_adj,join_mul,join_mul,p]
    exact join_dist (s x) (q x)

end BabaiDiameter.Diagonal
