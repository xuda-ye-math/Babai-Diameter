import BabaiDiameter.Diagonal.Corner

/-! A split with small off-diagonal part produces two families with controlled commutators. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

variable {f : α → Matrix (I ⊕ J) (I ⊕ J) ℂ}

def Off (f : α → Matrix (I ⊕ J) (I ⊕ J) ℂ) (b : ℝ) : Prop :=
  ∀ x, (f x - join (f x).toBlocks₁₁ (f x).toBlocks₂₂).opNorm ≤ b

omit [DecidableEq I] [DecidableEq J] in
theorem Off.cross (h : Off f b) (x : α) :
    (f x).toBlocks₁₂.opNorm ≤ b ∧ (f x).toBlocks₂₁.opNorm ≤ b := by
  let B := f x - join (f x).toBlocks₁₁ (f x).toBlocks₂₂
  have p : B.toBlocks₁₂ = (f x).toBlocks₁₂ := by
    ext i j
    exact sub_zero _
  have q : B.toBlocks₂₁ = (f x).toBlocks₂₁ := by
    ext i j
    exact sub_zero _
  rw [← p,← q]
  exact ⟨(opNorm_submatrix_le B Sum.inl_injective Sum.inr_injective).trans (h x),
    (opNorm_submatrix_le B Sum.inr_injective Sum.inl_injective).trans (h x)⟩

theorem first (p : Family f a) (h : Off f b) :
    Family (fun x => polarUnitary (f x).toBlocks₁₁) (a+6*b^2) where
  unit _ := polar_unitary _
  error x y := by
    have m := corner_close (p.unit x) (p.unit y) (h.cross x).1 (h.cross x).2 (h.cross y).2
    have n := corner_close (p.unit y) (p.unit x) (h.cross y).1 (h.cross y).2 (h.cross x).2
    rw [opNorm_sub_comm] at n
    have e : ((f x*f y).toBlocks₁₁ - (f y*f x).toBlocks₁₁).opNorm ≤ a :=
      (corner_norm _).trans (p.error x y)
    have t := (opNorm_sub_le_add_sub _ _ _).trans (add_le_add m e)
    exact ((opNorm_sub_le_add_sub _ _ _).trans (add_le_add t n)).trans_eq (by ring)

omit [DecidableEq I] [DecidableEq J] in
theorem Off.swap (h : Off f b) : Off (fun x =>
    (f x).submatrix (Equiv.sumComm J I) (Equiv.sumComm J I)) b := by
  let e := Equiv.sumComm J I
  intro x
  have eq : join ((f x).submatrix e e).toBlocks₁₁ ((f x).submatrix e e).toBlocks₂₂ =
      (join (f x).toBlocks₁₁ (f x).toBlocks₂₂).submatrix e e := by
    ext (i|i) (j|j) <;> rfl
  rw [eq,dist_relabel]
  exact h x

theorem second (p : Family f a) (h : Off f b) :
    Family (fun x => polarUnitary (f x).toBlocks₂₂) (a+6*b^2) :=
  first (p.relabel (Equiv.sumComm J I)) h.swap

theorem combine (p : Family f a) (h : Off f b)
    (x : Approx (fun i => polarUnitary (f i).toBlocks₁₁) ε)
    (y : Approx (fun i => polarUnitary (f i).toBlocks₂₂) ε) :
    Approx f (b+b^2+ε) := by
  apply (glue x y).near _ le_rfl
  intro i
  apply (opNorm_sub_le_add_sub _ _ _).trans
  apply add_le_add (h i)
  rw [opNorm_sub_comm]
  exact join_dist (corner_polar (p.unit i) (h.cross i).2)
    (corner_polar ((p.relabel (Equiv.sumComm J I)).unit i) (h.swap.cross i).2)

end BabaiDiameter.Diagonal
