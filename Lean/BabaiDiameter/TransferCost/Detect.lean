import BabaiDiameter.TransferCost.Setup

/-! A short word vanishing on the recorded coordinates cannot move any other factor. -/
set_option autoImplicit false
namespace BabaiDiameter.TransferCost
open Subgroup FactorAction Coordinates Records Layers Visible
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] {V : BallSystem G} {s t r X L C k a : ℝ} {S : Finset G}
  {b : ℕ} {ι : Type u} {T : ι → Type u} [∀ i, Group (T i)] {i j : ι}
  {q : G →* MulAut (∀ i, T i)} {w : ∀ i, T i} {M : Set ι}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]

namespace Setup
variable (h : Setup C X L V s q)
include h

omit [∀ i, IsSimpleGroup (T i)] in
theorem cube : L^2*s ≤ L^3*s :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.param.one (by decide)) h.sn

theorem isolate [DecidableEq ι] (le : L^2*s ≤ t)
    (seed : w ∈ (base V q).sets (L^2*s)) (active : w i ≠ 1)
    (l : ∀ j, w j ≠ 1 → ∀ y, y ∈ (point V q j).sets t) :
    Visible.full V q (20000*X^6*t) i :=
  Coordinates.isolate h.na (by linarith only [h.param.big]) (mul_nonneg h.pos h.sn)
    (h.inc.trans le) h.gen ((base V q).mono le seed) active l h.sz

theorem detect {I : Set ι} [DecidableEq ι] [Group.IsSolvable q.ker] (short : L^3*s ≤ r)
    (lift : ∀ i, Large C X (T i) → i ∉ I → ∀ y, y ∈ (point V q i).sets r)
    (obstruction : ∀ i, Large C X (T i) → ¬ Lifted V (20000*X^6*r) (T i)) :
    Detect V q (L^2*s) (I ∪ seen h.na V q (L^4*s)) := by
  intro w seed vanish
  have each (i : ι) (m : w i ≠ 1) (y : T i) : y ∈ (point V q i).sets r := by
    by_cases lg : Large C X (T i)
    · exact lift i lg (fun p => m (vanish i (.inl p))) y
    exact (point V q i).mono short (h.small lg y)
  have small (i : ι) (m : w i ≠ 1) : ¬ Large C X (T i) :=
    fun u => obstruction i u (Visible.factor h.na (h.isolate (h.cube.trans short) seed m each))
  funext i
  by_contra ne
  have z := h.isolate h.cube seed ne (fun j k => h.small (small j k))
  have n := h.pos
  have le : 20000*X^6*(L^3*s) ≤ L^4*s := by
    rw [← mul_assoc,pow_succ' L 3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.param.overhead
      (by positivity)) h.sn
  exact ne (vanish i (.inr (mem_seen h.na (fun y => (base V q).mono le (z y)))))

end Setup

end BabaiDiameter.TransferCost
