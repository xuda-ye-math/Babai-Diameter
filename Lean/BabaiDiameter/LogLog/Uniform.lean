import BabaiDiameter.LogLog.Successor
import BabaiDiameter.LogLog.Reduction

/-! All constants are chosen before selecting the marked example. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

universe u

theorem funded (e : Estimates) (bad : ¬ IndexedDiameter) :
    ∃ (s : Scales) (w : World s) (r : Rates s), Low.Funds w r := by
  obtain ⟨k,ready⟩ := Exclude.sufficient e
  obtain ⟨d⟩ := Screen.device (α:=1/10^244) (by positivity)
    (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  let A := max (10^600:ℝ) (max (10^20*d.K) (max (10^20*d.factorBound)
    (max (Low.n e:ℝ) (max gapCost (max e.C (e.b:ℝ))))))
  have limits := le_refl A
  simp only [A,max_le_iff] at limits
  obtain ⟨lo,ka,fa,lifts,gap,degree,outer⟩ := limits
  let q := max (10^600:ℝ) (max (k:ℝ) (A^10))
  have large : 10^600 ≤ q := le_max_left ..
  obtain ⟨s,eq,_⟩ := large_scales bad q 0
    ((pow_le_pow_right₀ (by norm_num) (by decide)).trans large)
  have high := large.trans_eq eq.symm
  have en : Exclude.Ready e s := ready ((le_max_of_le_right (le_max_left ..)).trans_eq eq.symm)
  let r : Rates s := ⟨d,A,lo,ka,fa,(le_max_of_le_right (le_max_right ..)).trans_eq eq.symm⟩

  obtain ⟨m⟩ := Mother.exists_model s high
  have l := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 400 ≤ 600)).trans high
  let w : World s := ⟨e,high,en,m,fun f => Classical.choice
    (Quantum.quotient_model f (f.control e en.lifts) l m.M m.lo m.hi m.model m.gap)⟩
  exact ⟨s,w,r,lifts,gap,degree,outer⟩

theorem indexed (cfsg : TauCeti.ClassificationStatement.{0}) : IndexedDiameter := by
  by_contra bad
  obtain ⟨e⟩ := estimates cfsg
  obtain ⟨s,w,r,h⟩ := funded e bad
  exact no_counterexample h

theorem uniform (cfsg : TauCeti.ClassificationStatement.{0}) : LogLogDiameter.{u} :=
  of_indexed cfsg (indexed cfsg)

end BabaiDiameter.LogLog
