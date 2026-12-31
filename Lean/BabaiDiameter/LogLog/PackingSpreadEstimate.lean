import BabaiDiameter.LogLog.PackingSpreadRecord

/-! Averaging over records and random samples bounds the number of large entries by the power drop. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

namespace Spread
variable {G I : Type} [Group G] (p : G →* Equiv.Perm I) (μ ν : Law G)
  (S : Finset I)

private theorem redraw_swap (f : G → G → ℝ) :
    ν.ex (fun y => μ.ex fun x => (redraw p ν S y).ex (fun z => f z x)) =
      ν.ex (fun y => μ.ex fun x => f y x) := by
  rw [Law.ex_comm ν μ,Law.ex_comm ν μ]
  exact μ.ex_congr fun x => redraw_mean p ν S (fun z => f z x)

variable [Fintype I] [DecidableEq I] {A : Finset G} {B : ℝ}
  (ne : A.Nonempty) (bp : 0 < B) (cols : Bound p A B)

include bp cols ne in
private theorem per_letter (y : G) (hy : y ∈ (unifOn A ne).support) (x : G) :
    let ν := unifOn A ne
    count B (prediction p μ (S.image (p y)) x) ≤
      loss p ν S y + (Fintype.card I:ℝ)/B^20 +
      B^3000*(2*(redraw p ν S y).ex (fun z => discrepancy p μ ν S z x)+
        2*discrepancy p μ ν S y x) := by
  intro ν
  have ha : y ∈ A := by simpa only [support_unifOn] using hy
  apply (record_bound p S ne cols μ _ x y ha).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg bp.le 3000)
  have e := (redraw p ν S y).ex_mono_support (fun z hz =>
    triangle p ν S μ (redraw_agrees p ν S hy hz) x)
  rwa [Law.ex_add,Law.ex_const_mul,Law.ex_const] at e

variable [Nonempty I]

include bp cols ne in
private theorem one_sample :
    let ν := unifOn A ne
    ν.ex (fun y => μ.ex fun x => count B (prediction p μ (S.image (p y)) x)) ≤
      S.card*log (Fintype.card I) + (Fintype.card I:ℝ)/B^20 +
      4*B^3000*ν.ex (fun y => μ.ex fun x => discrepancy p μ ν S y x) := by
  intro ν
  have e := ν.ex_mono_support fun y hy => μ.ex_mono (per_letter p μ S ne bp cols y hy)
  simp only [Law.ex_add,Law.ex_const_mul,Law.ex_const] at e
  rw [redraw_swap p μ ν S (discrepancy p μ ν S)] at e
  refine e.trans (add_le_add (add_le_add (loss_bound p ν S) le_rfl) ?_)
  exact le_of_eq (by ring)

variable (σ : Law (Finset I))

omit [DecidableEq I] [Nonempty I] in
def occupied (B : ℝ) := σ.ex fun T => μ.ex fun x => count B (prediction p μ T x)

include bp cols ne in
theorem comparison (symm : ∀ e : Equiv.Perm I, σ.map (fun T => T.image e) = σ) :
    occupied p μ σ B ≤
      σ.ex (fun T => (T.card:ℝ))*log (Fintype.card I) + (Fintype.card I:ℝ)/B^20 +
      4*B^3000*(power p μ σ - power p (extend μ (unifOn A ne)) σ) := by
  have e := σ.ex_mono fun T => one_sample p μ T ne bp cols
  simp only [Law.ex_add,Law.ex_const_mul,Law.ex_mul_const,Law.ex_const] at e
  rw [variance p μ (unifOn A ne) σ symm,
    invariant p (unifOn A ne) σ symm (fun T => μ.ex fun x => count B (prediction p μ T x))] at e
  exact e

end Spread

end BabaiDiameter.LogLog.Packing
