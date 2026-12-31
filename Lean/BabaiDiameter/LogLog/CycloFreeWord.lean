import BabaiDiameter.LogLog.CycloJointProjection
import BabaiDiameter.LogLog.CycloMultiple
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! Complexification of a rational action of a free group and the range of
the power test for short words. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog
open Polynomial

variable {I : Type} {d D Z : ℕ}

def complexShift (T : FreeGroup I →* Matrix (Fin d) (Fin d) ℚ) :
    FreeGroup I →* Module.End ℂ (Fin d → ℂ) :=
  (Cyclo.complexify d).toMonoidHom.comp T

namespace Cyclo
variable [DecidableEq I]

theorem length_product (w : List (FreeGroup I))
    (letters : ∀ x ∈ w, x ∈ Set.range FreeGroup.of) : w.prod.toWord.length ≤ w.length := by
  change w.prod.norm ≤ w.length
  induction w with
  | nil => exact le_rfl
  | cons b w ih =>
    obtain ⟨i,rfl⟩ := letters b (by simp)
    rw [List.prod_cons,List.length_cons]
    apply (FreeGroup.norm_mul_le _ _).trans
    rw [FreeGroup.norm_of,add_comm]
    exact Nat.add_le_add_right (ih (fun x hx => letters x (by simp [hx]))) 1

theorem length_power (b : FreeGroup I) (m : ℕ) : (b^m).toWord.length ≤ m*b.toWord.length := by
  change (b^m).norm ≤ m*b.norm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add_right ih _)

theorem free_frequencies (d2 : 2 ≤ D) (large : 10^10 ≤ Z) (small : D^1000 ≤ Z) (dim : d ≤ 2*Z)
    (T : FreeGroup I →* Matrix (Fin d) (Fin d) ℚ)
    (bound : ∀ b : FreeGroup I, b.toWord.length ≤ Z^77 →
      ∀ i j, |((T b i j:ℚ):ℝ)| ≤ Real.exp (20*(Z:ℝ)^2))
    (rel : ∀ b : FreeGroup I, b.toWord.length ≤ Z^5 →
      ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ D ∧ aeval (T b) f = 0) :
    Joint.Frequencies D Z (Set.range FreeGroup.of) (complexShift T) := by
  intro w letters len
  have le := (length_product w letters).trans len
  obtain ⟨f,mon,deg,zero⟩ := rel w.prod le
  have zp : 0 < Z := by omega
  have power : (w.prod^(Z^6)).toWord.length ≤ Z^77 := by
    apply ((length_power w.prod _).trans (Nat.mul_le_mul_left _ le)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right zp (by decide)
  have entries := bound _ power
  rw [map_pow] at entries
  obtain ⟨A,size,roots,spec,kill,_⟩ :=
    finite_frequencies d2 large small dim (T w.prod) ((Group.isUnit _).map T) f mon deg zero entries
  exact ⟨A,size,roots,spec,kill⟩

end Cyclo

end BabaiDiameter.LogLog
