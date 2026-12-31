import BabaiDiameter.LogLog.QuantumBlocksShift

/-! Coarse labels of a unit phase. Both grid translations are fixed
once for the whole diagonal observable. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Classical

namespace Cluster

variable {I J K A : Type} {m d : ℝ}

abbrev Tiles (m : ℝ) := Fin ⌈4*m⌉₊ × Fin ⌈4*m⌉₊

variable [Fintype I]

theorem off_recoding {b : I → J} {c : I → K} (R : Matrix I I ℂ)
    (refine' : ∀ i j, b i = b j → c i = c j) : off R c ≤ off R b := by
  unfold off
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases e : b i = b j
  · simp [e,refine' i j e]
  rw [ite_eq_right e]
  split
  · positivity
  exact le_rfl

theorem square_grid [DecidableEq I] {ρ : Matrix I I ℂ}
    (st : State ρ) (z : I → ℂ) (uni : ∀ i, ‖z i‖ = 1) (big : 10^10 ≤ m)
    (move : (CFC.sqrt ρ*diagonal z-diagonal z*CFC.sqrt ρ).frobeniusNorm ≤ 1/m^300) :
    ∃ c : I → Tiles m, (∀ i j, z i = z j → c i = c j) ∧
      off (CFC.sqrt ρ) c ≤ 1/m^80 ∧
      (∀ i j, c i = c j → ‖z i-z j‖^2 ≤ 2/m^2) := by
  let R := CFC.sqrt ρ
  have p : 1 ≤ m := by linarith only [big]
  have mp := zero_lt_one.trans_le p
  have unit : R.frobeniusNorm^2 = 1 := Plateau.norm_sq st
  have cost : (∑ i, ∑ j, ‖z i-z j‖^2*‖R i j‖^2) ≤ (1/m^300)^2 := by
    apply le_trans _ (pow_le_pow_left₀ (frobeniusNorm_nonneg _) move 2)
    rw [frobeniusNorm_sq]
    refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    rw [Matrix.sub_apply,mul_diagonal,diagonal_mul,mul_comm _ (z j),
      ← sub_mul,norm_mul,mul_pow,norm_sub_rev (z j)]
  have re (i : I) := (Complex.abs_re_le_norm (z i)).trans_eq (uni i)
  have im (i : I) := (Complex.abs_im_le_norm (z i)).trans_eq (uni i)
  obtain ⟨n,r,u⟩ := grid_shift big R unit z cost (fun i => (z i).re) re
    (fun i j => Complex.abs_re_le_norm (z i-z j))
  obtain ⟨l,s,v⟩ := grid_shift big R unit z cost (fun i => (z i).im) im
    (fun i j => Complex.abs_im_le_norm (z i-z j))
  let x (i : I) := tick m r (z i).re
  let y (i : I) := tick m s (z i).im
  let c (i : I) : Tiles m :=
    (⟨x i,tick_lt p r (re i)⟩,⟨y i,tick_lt p s (im i)⟩)
  have eq (i j : I) : c i = c j ↔ x i = x j ∧ y i = y j := by
    simp only [c,Prod.mk.injEq,Fin.mk.injEq]
  refine ⟨c,?_,?_,?_⟩
  · intro i j e
    apply (eq i j).mpr
    simp [x,y,e]
  · apply (off_recoding (b:=fun i => (x i,y i)) R
      (fun i j e => (eq i j).mpr (Prod.mk.inj e))).trans
    apply (off_refine R x y).trans
    apply (add_le_add u v).trans
    field_simp
    have h : m^1 ≤ m^10 := pow_le_pow_right₀ p (by decide)
    rw [pow_one] at h
    linarith only [big,h]
  intro i j e
  obtain ⟨a,b⟩ := (eq i j).mp e
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,← sq,← sq]
  apply (add_le_add (tick_close mp (re i) (re j) a) (tick_close mp (im i) (im j) b)).trans_eq
  ring

end Cluster
end BabaiDiameter.LogLog.Quantum
