import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Interpolation by a square minor. A failed interpolation adds an independent row and column. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ShiftSpace
open Matrix

variable {n : ℕ} {A B : Type}

theorem full_span {D : Matrix (Fin n) (Fin n) ℚ} (h : D.det ≠ 0)
    {V : Submodule ℚ (Fin n → ℚ)} (rows : ∀ i, D i ∈ V) : V = ⊤ := by
  apply top_unique
  intro v _
  have t : (v ᵥ* D⁻¹) ᵥ* D = v := by
    rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), vecMul_one]
  rw [← t, vecMul_eq_sum (v ᵥ* D⁻¹) D]
  exact V.sum_mem fun i _ => V.smul_mem _ (rows i)

def grow (r : Fin n → A) (x : A) : Fin (n + 1) → A :=
  (Sum.elim r (fun _ : Fin 1 => x)) ∘ finSumFinEquiv.symm

theorem grow_forall {p : A → Prop} {r : Fin n → A} {x : A} (hr : ∀ i, p (r i))
    (hx : p x) (i : Fin (n + 1)) : p (grow r x i) := by
  unfold grow
  rw [Function.comp_apply]
  cases (finSumFinEquiv (m := n) (n := 1)).symm i with
  | inl j => exact hr j
  | inr _ => exact hx

def square (f : A → B → ℚ) (r : Fin n → A) (c : Fin n → B) :
    Matrix (Fin n) (Fin n) ℚ := of fun i j => f (r i) (c j)

theorem enlarge {f : A → B → ℚ} {r : Fin n → A} {c : Fin n → B}
    (h : (square f r c).det ≠ 0) {x : A} {y : B}
    (ne : ((fun j => f x (c j)) ᵥ* (square f r c)⁻¹) ⬝ᵥ (fun i => f (r i) y) ≠ f x y) :
    (square f (grow r x) (grow c y)).det ≠ 0 := by
  let D := square f r c
  let F : Matrix (Fin n) (Fin 1) ℚ := of fun i _ => f (r i) y
  let G : Matrix (Fin 1) (Fin n) ℚ := of fun _ j => f x (c j)
  let H : Matrix (Fin 1) (Fin 1) ℚ := of fun _ _ => f x y
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  have eq : square f (grow r x) (grow c y) = reindex e e (fromBlocks D F G H) := by
    ext i j
    change f (Sum.elim r (fun _ : Fin 1 => x) (e.symm i))
      (Sum.elim c (fun _ : Fin 1 => y) (e.symm j)) = fromBlocks D F G H (e.symm i) (e.symm j)
    cases e.symm i <;> cases e.symm j <;> rfl
  let := invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr h)
  rw [eq, det_reindex_self, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    det_eq_elem_of_subsingleton (H - G * D⁻¹ * F) 0, Matrix.sub_apply]
  exact mul_ne_zero h (sub_ne_zero.mpr ne.symm)

end BabaiDiameter.LogLog.ShiftSpace
