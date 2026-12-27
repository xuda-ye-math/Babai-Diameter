import BabaiDiameter.Diagonal.Gap
import BabaiDiameter.Diagonal.Unitary
import BabaiDiameter.Diagonal.Crossing

/-! An alternative between scalar approximation and a controlled orthogonal splitting. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

open scoped Classical
variable {f : α → Matrix I I ℂ}

theorem scalar (h : ∀ x, ∃ z : ℂ, ‖z‖ = 1 ∧ (f x - z • (1 : Matrix I I ℂ)).opNorm ≤ ε) :
    Approx f ε := by
  choose z p q using h
  refine ⟨1,one_mem _,fun x _ => z x,fun x _ => p x,fun x => ?_⟩
  simpa only [coord,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,smul_one_eq_diagonal] using q x

theorem split [Nonempty I] (h : Family f a)
    (tp : 0 < τ) (ep : 0 ≤ ε) (cost : a ≤ τ*ε)
    (size : (Fintype.card I:ℝ)*ε ≤ b) (large : (Fintype.card I:ℝ)*τ ≤ D) :
    Approx f D ∨ ∃ U ∈ unitaryGroup I ℂ, ∃ p : I → Prop,
      Nonempty {i // p i} ∧ Nonempty {i // ¬p i} ∧
      Off (fun x => (coord U (f x)).submatrix (Equiv.sumCompl p) (Equiv.sumCompl p)) b := by
  by_cases close : ∀ x, ∃ z : ℂ, ‖z‖ = 1 ∧ (f x - z • (1 : Matrix I I ℂ)).opNorm ≤ D
  · exact .inl (scalar close)
  push Not at close
  obtain ⟨x,far⟩ := close
  obtain ⟨U,u,d,v,g⟩ := spectral (h.unit x)
  let j := Classical.arbitrary I
  have t := far (d j) (v j)
  rw [← coord_dist u,g,coord_scalar u,smul_one_eq_diagonal,diagonal_sub] at t
  have ne : ¬∀ i, ‖d i - d j‖ ≤ (Fintype.card I:ℝ)*τ := fun c =>
    t.not_ge ((opNorm_diagonal_le (by positivity) c).trans large)
  push Not at ne
  obtain ⟨i,ij⟩ := ne
  obtain ⟨p,r,s,e⟩ := gap d tp.le ij
  refine .inr ⟨U,u,p,⟨i,r⟩,⟨j,s⟩,?_⟩
  let E := Equiv.sumCompl p
  have hd : (coord U (f x)).submatrix E E = diagonal (d ∘ E) := by
    rw [g,submatrix_diagonal_equiv]
  apply off ((h.basis u).relabel E) x hd tp ep cost
  · rwa [Fintype.card_congr E]
  · exact fun l r => e _ _ l.2 r.2

end BabaiDiameter.Diagonal
