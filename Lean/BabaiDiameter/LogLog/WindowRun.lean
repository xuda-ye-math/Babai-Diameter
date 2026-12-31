import BabaiDiameter.LogLog.WindowGrid
import BabaiDiameter.LogLog.WindowEntropy
import BabaiDiameter.Walk.Minimizer

/-! The data of a commutator segment in one alphabet, assuming that
its last minimum has not decreased by the required factor. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Window
open Matrix Real Vtlean.NonVN
open scoped commutatorElement

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r : ℕ}

structure Run (k X : ℝ) (S : Finset G) (v : G → ℝ) (R : ℝ) (A : Finset G) (r : ℕ) where
  reg : Regime k X
  integral : ∃ m : ℕ, X = m
  off : 0 ≤ R ∧ R ≤ X^7
  near : 1/2 ≤ l2Norm v
  norm : l2Norm v ≤ 2
  adm : Admissible A
  small : (A.card:ℝ) ≤ 20*X
  cover : S ⊆ ball A (⌈4*X⌉₊:ℝ)
  short : A ⊆ ball S (radiusScale k X^1902)
  vol : log ((ball A (walkScale k X * X^12)).card:ℝ) ≤ X
  ambient : log (Fintype.card G) ≤ exp X
  mean : X^5 * walkScale k X * stepEnergy (unifOn A ⟨1,adm.unit⟩) v ≤ 1/100
  rank_min : 100000 ≤ r
  rank_max : (r:ℝ) ≤ X^2
  witness : ℕ → G
  conjugator : ℕ → G
  recurrence : ∀ {i}, i < commutatorDepth k X →
    conjugator i ∈ ball A (⌈2*X⌉₊:ℝ) ∧ witness (i+1) =
      ⁅witness i,conjugator i * witness i * (conjugator i)⁻¹⁆
  witness_spec : ∀ {i}, i ≤ commutatorDepth k X →
    witness i ∈ ball A (radiusScale k X^2) ∧ witness i ≠ 1 ∧
    ∀ E, (regularAction G).AdmissibleProjection (S ∪ A) (radiusScale k X) r E →
      (regularAction G).motion E (witness i) ≤ 2 / radiusScale k X
  a : ℝ
  b : ℝ
  lo : exp (-3*X) ≤ a
  hi : b ≤ 1/radiusScale k X^3000
  range : log b - log a ≤ logRange k X
  bounds : ∀ {i j}, i ≤ commutatorDepth k X → j ≤ rows X + 1 →
    let E := singleEnergy v (referenceLaw reg adm) (witness i) (cap X R j) (width X j)
    a ≤ E ∧ 17*E ≤ b
  no_endpoints : ∀ V : BallSystem G, ∀ F : ℝ, 0 < F →
    ¬ ManyEndpoints A V X (radiusScale k X) F r

namespace Run
variable (h : Run k X S v R A r)
include h

theorem radius_exceeds : 1 < radiusScale k X := by linarith only [h.reg.scale_large]
theorem norm_le_exp : l2Norm v ≤ exp X := h.norm.trans (by linarith only [h.reg.xpos,add_one_le_exp X])

theorem usable {j : ℕ} (hj : j ≤ rows X + 1) :
    X^2 ≤ cap X R j ∧ cap X R j ≤ X^8 ∧
    0 ≤ width X j ∧ width X j ≤ 1/4 := by
  obtain ⟨bl,bu⟩ := density_bounds h.reg h.off hj
  obtain ⟨cl,cu⟩ := center_bounds h.reg hj
  have xp := h.reg.positive
  exact ⟨by linarith [h.reg.cubic,sq_nonneg X], by linarith [show 0 ≤ X^8 by positivity],
    (by positivity : 0 ≤ 1/X).trans cl, cu.trans ((div_le_iff₀ xp).mpr (by linarith [h.reg.large]))⟩

theorem amin : 0 < h.a := (exp_pos _).trans_le h.lo

theorem interval {x y : ℝ} (hx : h.a ≤ x ∧ x ≤ h.b) (hy : h.a ≤ y ∧ y ≤ h.b) :
    log x - log y ≤ logRange k X :=
  (sub_le_sub (log_le_log (h.amin.trans_le hx.1) hx.2) (log_le_log h.amin hy.1)).trans h.range

end Run
end BabaiDiameter.LogLog.Window
