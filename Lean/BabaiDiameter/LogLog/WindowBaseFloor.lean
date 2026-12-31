import BabaiDiameter.LogLog.WindowBaseScale
import BabaiDiameter.LogLog.WindowBaseEscape
import BabaiDiameter.Energy.Constrained
import BabaiDiameter.Walk.Costs

/-! A lower bound on the energy of every short nonidentity letter. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window
open Vtlean.NonVN Matrix Real

namespace Base

theorem cost_floor {U m : ℕ} {E : ℝ} (large : 100 ≤ U) (mp : 0 < (m : ℝ))
    (vol : log (m : ℝ) ≤ (U : ℝ)) (nn : 0 ≤ E) (cost : 1 / 2 ≤ (m : ℝ) * √E) :
    exp (-3 * (U : ℝ)) ≤ E := by
  have le : (m : ℝ) ≤ exp U := (log_le_iff_le_exp mp).mp vol
  have up : 100 ≤ (U : ℝ) := by exact_mod_cast large
  have lower : 4 ≤ exp U := by linarith only [up, add_one_le_exp (U : ℝ)]
  have freq : 4 * (m : ℝ) ^ 2 ≤ exp (3 * (U : ℝ)) := by
    apply (mul_le_mul lower (pow_le_pow_left₀ mp.le le 2) (sq_nonneg _) (exp_pos _).le).trans
    rw [← pow_succ', ← exp_nat_mul]
    norm_num
  have sq := pow_le_pow_left₀ (by norm_num) cost 2
  rw [mul_pow, sq_sqrt nn] at sq
  rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), mul_comm]
  exact le_trans (by linarith only [sq] : 1 ≤ 4 * (m : ℝ) ^ 2 * E)
    (mul_le_mul_of_nonneg_right freq nn)

theorem conjugate_energy {G : Type} [Group G] [Fintype G] {k X b : ℝ}
    (reg : Regime k X) {A : Finset G} (aa : Admissible A) (small : (A.card : ℝ) ≤ 20 * X)
    (lo : X ^ 2 ≤ b) (v z : G → ℝ) (x : G) :
    ∀ t ∈ conjugates A {x} ⌈2 * X⌉₊,
      displacement (v + z) t ≤ √(energy v (referenceLaw reg aa) x b z) := by
  rintro _ ⟨g, hg, t, ht, rfl⟩
  rw [Set.mem_singleton_iff.mp ht]
  have dom := (reference_translation reg aa small hg).2.mono (exp_le_exp.mpr lo)
  have bound := le_cappedMax ((sq_nonneg _).trans lo) dom (quadratic v x z)
  rw [Law.ex_pure] at bound
  exact le_sqrt_of_sq_le bound

end Base

theorem floor {G : Type} [Group G] [Fintype G] [DecidableEq G] [Nontrivial G]
    {k X : ℝ} {U : ℕ} {S : Finset G} (reg : Regime k X) (large : 100 ≤ U)
    (le : (U : ℝ) ≤ X) (_adm : Admissible S)
    (vol : Real.log ((ball S (radiusScale k X ^ 3000)).card : ℝ) ≤ (U : ℝ))
    {A : Finset G} (aa : Admissible A) (sub : A ⊆ ball S (radiusScale k X ^ 1902))
    (small : (A.card : ℝ) ≤ 20 * X)
    (escape : ∀ x ∈ ball S (radiusScale k X ^ 2000), x ≠ 1 →
      ∃ y ∈ Subgroup.normalClosure ({x} : Set G), y ∉ ball S (radiusScale k X ^ 3000))
    {v₀ : G → ℝ} (detect : ∀ g, displacement v₀ g < 1 → g ∈ ball S (radiusScale k X ^ 1902))
    {v z : G → ℝ} (near : l2Norm (v + z - v₀) ≤ 1 / 4)
    {x : G} (hx : x ∈ ball A (radiusScale k X ^ 2)) (nx : x ≠ 1)
    {b : ℝ} (lo : X ^ 2 ≤ b) :
    Real.exp (-3 * (U : ℝ)) ≤ energy v (referenceLaw reg aa) x b z := by
  classical
  let T := (conjugates A {x} ⌈2 * X⌉₊).toFinset
  have eq : (T : Set G) = conjugates A {x} ⌈2 * X⌉₊ := Set.coe_toFinset _
  obtain ⟨y, hy, miss⟩ := escape x (Base.short_inclusion reg sub hx) nx
  have gen : y ∈ Subgroup.closure (T : Set G) := by
    rw [eq, ← stage, Base.short_closure reg (vol.trans le) aa sub hx]
    exact hy
  have reach (g : G) (hg : displacement v₀ g < 1) : g ∈ ball S (radiusScale k X ^ 3000) :=
    ball_mono (pow_le_pow_right₀ (Base.qone reg) (by decide : 1902 ≤ 3000)) (detect g hg)
  have steps : ∀ t ∈ (T : Set G),
      displacement (v + z) t ≤ √(energy v (referenceLaw reg aa) x b z) := by
    rw [eq]
    exact Base.conjugate_energy reg aa small lo v z x
  exact Base.cost_floor large (Vtlean.NonVN.card_pos _ _) vol
    (energy_nonneg _ _ _ ((sq_nonneg _).trans lo) _)
    (Base.escape_cost (sqrt_nonneg _) steps near reach gen miss)

end BabaiDiameter.LogLog.Window
