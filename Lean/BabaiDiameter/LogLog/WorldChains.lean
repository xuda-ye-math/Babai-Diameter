import BabaiDiameter.LogLog.WorldBase
import BabaiDiameter.LogLog.OrbitTests

/-! Both the original and all induced models test short chains.
A single cardinal estimate suffices for all conjugacy orbits. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical

namespace World
variable {s : Scales} (w : World s) (f : Frame s)

theorem lower : 2 ≤ Fintype.card (w.q f).J := by
  have base : (2:ℝ) ≤ Fintype.card w.d.I :=
    le_trans (by linarith only [s.W_large] : (2:ℝ) ≤ s.W)
      ((le_self_pow₀ s.W1 (by decide)).trans w.d.lo)
  have lo : 2 ≤ Fintype.card w.d.I := by exact_mod_cast base
  have h := (Nat.pow_le_pow_left lo 6).trans (w.q f).lower
  omega

theorem upper : (Fintype.card (w.q f).J:ℝ) ≤ (s.a.Y:ℝ)^12 := by
  apply (Nat.cast_le.mpr (w.q f).upper).trans
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) w.d.hi 6).trans_eq (pow_mul _ 2 6).symm

include w
set_option maxRecDepth 4096 in
theorem chains : s.Chains s.count := by
  have big := w.big (by decide : 400 ≤ 600)
  refine ⟨?_,fun f => Quantum.chain_count big f.V (w.q f).N (w.upper f)
    (w.q f).localModel (w.q f).gap⟩
  have hi := w.d.hi.trans (pow_le_pow_right₀ (show 1 ≤ (s.a.Y:ℝ) by linarith only [s.Y2])
    (by decide : 2 ≤ 12))
  have sub := s.original.mono (pow_le_pow_right₀ s.P1 (by decide : 100000 ≤ (10^7:ℕ)))
  exact Quantum.chain_count big s.original w.d.M hi
    (w.d.model.shrink (s.original.one (by positivity)) (fun _ h => s.original.inv h)
      sub (Exclude.precision s (by decide))) (w.d.gap.mono sub
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))))

theorem orbits (S : Finset f.Q) (x : f.Q)
    (hs : S ⊆ f.V.sets ((s.P:ℝ)^60)) (hx : x ∈ f.V.sets ((s.P:ℝ)^60)) :
    ∃ F : Finset f.Q, F ⊆ ball S (s.count:ℝ) ∧ F.card < s.count ∧
      ∀ y ∈ f.V.sets ((s.P:ℝ)^60), (∀ g ∈ F, Commute y (g*x*g⁻¹)) →
        ∀ g ∈ Subgroup.closure (S:Set f.Q), Commute y (g*x*g⁻¹) :=
  orbit (w.big (by decide)) s.count_pos w.count_small w.chains f S x hs hx

end World
end BabaiDiameter.LogLog
