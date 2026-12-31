import BabaiDiameter.LogLog.SegmentPaleCost

/-! The short centralizer chain yields a common law-dependent conjugator. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge.Segment
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder commutatorElement Classical

namespace Pale

variable {s : Scales} {x : Stage s} {cut : Cutoff s.a.A s.P}

theorem pass (w : World s) (r : Rates s) (st : x.Stalled cut s.count)
    (deny : ¬ r.Resolves w cut x) {X : Type} (μ : Law X) (z : X → x.f.Q)
    (good : ∀ i, z i ∈ x.balls.sets ((s.R:ℝ)^(0.1:ℝ)) ∧ z i ≠ 1)
    {y : x.f.Q} (hy : y ∈ x.balls.sets ((s.R:ℝ)^(1/8:ℝ))) (ny : y ≠ 1) :
    ∃ g ∈ x.balls.sets ((s.R:ℝ)^(0.1:ℝ)),
      1/(s.count:ℝ) ≤ μ.pr (fun i => ⁅z i,g*y*g⁻¹⁆ ≠ 1) := by
  have sub := (Active.short_six st).trans
    (x.f.V.mono (pow_le_pow_right₀ s.P1 (by decide : 6 ≤ 60)))
  have short := x.balls.mono (le_self_pow₀ s.R1 (by decide : (1200:ℕ) ≠ 0))
  have ys := short (x.balls.mono (Real.rpow_le_self_of_one_le s.R1 (by norm_num)) hy)
  obtain ⟨F,len,count,extend⟩ :=
    w.orbits x.f (x.balls.sets 1) y ((Active.starts x).trans sub) (sub ys)
  have cover (i : X) : ∃ g ∈ F, ⁅z i,g*y*g⁻¹⁆ ≠ 1 := by
    have e := short (x.balls.mono (Real.rpow_le_self_of_one_le s.R1 (by norm_num)) (good i).1)
    by_contra! none
    apply Active.not_disjoint w r st deny ys (Active.short_six st e) ny (good i).2
    have h (g : x.f.Q) (hg : g ∈ F) : Commute (z i) (g*y*g⁻¹) :=
      commutatorElement_eq_one_iff_commute.mp (none g hg)
    exact fun g => (extend (z i) (sub e) h g (by rw [(x.table (le_refl 1)).generates]; trivial)).symm
  have all : μ.pr (fun i => ∃ g ∈ F, ⁅z i,g*y*g⁻¹⁆ ≠ 1) = 1 :=
    Law.pr_eq_one_iff.mpr (fun i _ => cover i)
  by_contra! none
  have small (g : x.f.Q) (hg : g ∈ F) : μ.pr (fun i => ⁅z i,g*y*g⁻¹⁆ ≠ 1) ≤ 1/(s.count:ℝ) :=
    (none g (x.balls.mono (count_radius w) (Active.letters_bound x (Nat.cast_nonneg _) (len hg)))).le
  have z := μ.pr_exists_mem_le_card_mul F (E := fun g i => ⁅z i,g*y*g⁻¹⁆ ≠ 1) small
  rw [all,mul_one_div,le_div_iff₀ (Nat.cast_pos.mpr s.count_pos),one_mul] at z
  exact Nat.not_le_of_lt count (Nat.cast_le.mp z)

end Pale
end BabaiDiameter.LogLog.Bridge.Segment
