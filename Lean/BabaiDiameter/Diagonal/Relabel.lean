import BabaiDiameter.Diagonal.Basis

/-! Transport of approximate diagonalization across an equivalence of index sets. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

theorem unit_relabel (e : J ≃ I) {A : Matrix I I ℂ} (u : A ∈ unitaryGroup I ℂ) :
    A.submatrix e e ∈ unitaryGroup J ℂ := by
  have h : Aᴴ*A = 1 := u.1
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose,conjTranspose_submatrix,
    submatrix_mul_equiv,h,submatrix_one_equiv]

omit [DecidableEq I] [DecidableEq J] in
theorem dist_relabel (e : J ≃ I) (A B : Matrix I I ℂ) :
    (A.submatrix e e - B.submatrix e e).opNorm = (A-B).opNorm :=
  opNorm_submatrix_equiv (A-B) e e

variable {f g : α → Matrix I I ℂ}

theorem Family.relabel (h : Family f a) (e : J ≃ I) :
    Family (fun x => (f x).submatrix e e) a where
  unit _ := unit_relabel e (h.unit _)
  error x y := by
    rw [submatrix_mul_equiv,submatrix_mul_equiv,dist_relabel]
    exact h.error _ _

theorem Approx.relabel (h : Approx f ε) (e : J ≃ I) :
    Approx (fun x => (f x).submatrix e e) ε := by
  obtain ⟨U,u,d,t,s⟩ := h
  refine ⟨_,unit_relabel e u,fun x => d x ∘ e,fun x i => t x (e i),fun x => ?_⟩
  rw [coord,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,
    ← submatrix_diagonal_equiv,dist_relabel]
  exact s x

theorem Approx.back (e : J ≃ I)
    (h : Approx (fun x => (f x).submatrix e e) ε) : Approx f ε := by
  simpa only [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] using h.relabel e.symm

theorem Approx.near (h : Approx f ε) (close : ∀ x, (g x - f x).opNorm ≤ b)
    (bound : b+ε ≤ a) : Approx g a := by
  obtain ⟨U,u,d,t,s⟩ := h
  refine ⟨U,u,d,t,fun x => ?_⟩
  apply (opNorm_sub_le_add_sub _ (coord U (f x)) _).trans
  rw [coord_dist u]
  exact (add_le_add (close x) (s x)).trans bound

end BabaiDiameter.Diagonal
