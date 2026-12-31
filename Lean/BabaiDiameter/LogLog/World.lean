import BabaiDiameter.LogLog.WorldModel
import BabaiDiameter.LogLog.Internal
import BabaiDiameter.LogLog.FrozenApply
import BabaiDiameter.LogLog.Prefix

/-! Consequences uniform in the frame and independent of the current
table. In particular these apply inside any auxiliary passage. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical

namespace World
variable {s : Scales} (w : World s)
include w

theorem exclude : Exclusion s := by
  intro f h
  have eq := w.normal f ⊤ inferInstance (.inr (fun x _ => f.V.mono
    (s.short_le_six.trans (pow_le_pow_right₀ s.P1 (by decide))) (h x)))
  exact top_ne_bot eq

theorem one : OnePassage s s.count := by
  intro f
  obtain ⟨a⟩ := w.amplified f
  exact one_pass w.ready w.large f (w.data a) (w.normal f) s.count_pos s.count_le (w.orbits f)

theorem conjugators (f : Frame s) (A : Finset f.Q) (adm : Admissible A)
    (sub : A ⊆ f.V.sets ((s.P:ℝ)^10)) (z : f.Q) (nz : z ≠ 1)
    (sz : z ∈ f.V.sets ((s.P:ℝ)^10)) :
    ∃ F : Finset f.Q, F ⊆ ball A (s.W^5/10) ∧ (F.card:ℝ) ≤ s.W^5 ∧
      ¬ Small s.B (Subgroup.closure ((fun g => g*z*g⁻¹) '' (F:Set f.Q))) := by
  obtain ⟨a⟩ := w.amplified f
  exact sparse w.ready w.large f (w.data a) (w.normal f) s.count_pos s.count_le (w.orbits f)
    A adm sub z nz sz

theorem freeze (f : Frame s) (T : Finset f.Q) (short : T ⊆ f.V.sets (s.short*s.W^3))
    (sol : Group.IsSolvable (Subgroup.closure (T:Set f.Q))) (nt : ∃ x ∈ T, x ≠ 1) :
    ∃ z ∈ ball T (Real.sqrt (s.P:ℝ)), z ≠ 1 ∧ z ∈ f.V.sets ((s.P:ℝ)^6) ∧
      log ((T.image (fun g => g*z*g⁻¹)).card:ℝ) ≤ 10^530*s.W^3 := by
  obtain ⟨a⟩ := w.amplified f
  exact freezing w.large f a.M a.dim a.model a.gap T short sol nt

end World
end BabaiDiameter.LogLog
