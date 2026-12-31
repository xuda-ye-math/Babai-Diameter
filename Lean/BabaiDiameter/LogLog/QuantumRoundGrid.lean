import BabaiDiameter.LogLog.QuantumEnsemble
import BabaiDiameter.LogLog.TraceGap

/-! Rounding from below. Move each of B thresholds inside its prescribed
interval to leave a gap at every eigenvalue. At most two copies are lost
per coordinate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {B : ℕ}

theorem rounded_count {t : Fin B → ℝ} (bp : 0 < B)
    (grid : ∀ j, (j.val:ℝ) + 1 ≤ B * t j ∧ (B:ℝ) * t j ≤ j.val + 2)
    {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    (∑ j, above (t j) x) ≤ (B:ℝ)*x ∧ (B:ℝ)*x ≤ (∑ j, above (t j) x) + 2 := by
  let S := Finset.univ.filter fun j => t j < x
  let m := S.card
  have b : 0 < (B:ℝ) := by positivity
  have card : Fintype.card S = m := Fintype.card_coe _
  have eq : ∑ j, above (t j) x = (m:ℝ) := Finset.sum_boole _ _
  rw [eq]
  constructor
  · by_contra! h
    have mp : 0 < m := Nat.cast_pos.mp ((mul_nonneg b.le lo).trans_lt h)
    have bound (j : S) : j.val.val < m-1 := by
      have lt : t j.val < x := (Finset.mem_filter.mp j.property).2
      have le : (j.val.val:ℝ) + 1 < m :=
        ((grid j.val).1.trans_lt (mul_lt_mul_of_pos_left lt b)).trans h
      have small : j.val.val + 1 < m := by exact_mod_cast le
      omega
    let f (j : S) : Fin (m-1) := ⟨j.val.val,bound j⟩
    have injective : Function.Injective f := fun _ _ e =>
      Subtype.ext (Fin.ext (congrArg (fun z : Fin (m-1) => z.val) e))
    have c := Fintype.card_le_of_injective f injective
    rw [card,Fintype.card_fin] at c
    omega
  · by_contra! h
    have msmall : m < B := by
      have p := mul_le_of_le_one_right b.le hi
      exact Nat.cast_lt.mp (by linarith only [p,h] : (m:ℝ) < B)
    have bound (j : Fin (m+1)) : j.castLE msmall ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(mul_lt_mul_iff_right₀ b).mp ?_⟩
      apply (grid _).2.trans_lt
      exact (add_le_add_left (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)) (2:ℝ)).trans_lt h
    let f (j : Fin (m+1)) : S := ⟨_,bound j⟩
    have injective : Function.Injective f := fun _ _ e => Fin.ext (congrArg (fun y : S => y.val.val) e)
    have c := Fintype.card_le_of_injective f injective
    rw [card,Fintype.card_fin] at c
    omega

theorem rounding_grid {I : Type} [Fintype I] [Nonempty I] (v : I → ℝ) (bp : 0 < B) :
    ∃ t : Fin B → ℝ,
      (∀ j, (j.val:ℝ)+1 ≤ B*t j ∧ (B:ℝ)*t j ≤ j.val+2) ∧
      ∀ j i, 1 / (20*(B:ℝ)*Fintype.card I) ≤ |v i - t j| := by
  let d : ℝ := Fintype.card I
  have dp : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have b : 0 < (B:ℝ) := Nat.cast_pos.mpr bp
  have room : 3 * (1/(20*d)) * d ≤ 1 := by field_simp; norm_num
  choose u low high avoid using fun j : Fin B =>
    Trace.interval (fun i => (B:ℝ)*v i - j.val) (by positivity : 0 < 1/(20*d)) room
  let t (j : Fin B) := ((j.val:ℝ)+u j)/B
  have e (j : Fin B) : (B:ℝ)*t j = j.val + u j := mul_div_cancel₀ _ b.ne'
  refine ⟨t,?_,?_⟩
  · intro j
    rw [e]
    exact ⟨add_le_add_right (low j) _,add_le_add_right (high j) _⟩
  · intro j i
    apply (mul_le_mul_iff_right₀ b).mp
    rw [← abs_of_pos b,← abs_mul,abs_of_pos b,mul_sub,e,← sub_sub]
    apply le_trans _ (avoid j i)
    change (B:ℝ) * (1/(20*B*d)) ≤ 1/(20*d)
    exact le_of_eq (by field_simp)

end BabaiDiameter.LogLog.Quantum
