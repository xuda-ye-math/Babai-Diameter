import BabaiDiameter.LogLog.FrozenApply
import BabaiDiameter.LogLog.Sparse
import BabaiDiameter.LogLog.OrbitTests

/-! The hypotheses of the internal record bound. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Records
open Real Vtlean.NonVN
open scoped Classical

variable {G Y : Type} [Group G] {A T V D S : Finset G} {s : Scales} {f : Frame s}
  {m : ℕ} {σ : ℝ}

structure Data (s : Scales) (f : Frame s) (m : ℕ) (A T : Finset f.Q) (σ : ℝ) : Prop where
  large : 10^600 ≤ s.q
  mp : 1 ≤ m
  ml : (m:ℝ) ≤ 10^501*s.W
  chains : s.Chains m
  short : A ⊆ f.V.sets s.short
  inside : T ⊆ ball A (2*(m:ℝ)+6)
  nodis : ∀ x ∈ ball A (4*(m:ℝ)+12), x ≠ 1 →
    ∀ y ∈ Subgroup.closure (A:Set f.Q), y ≠ 1 → y ∈ f.V.sets ((s.P:ℝ)^6) →
      ¬∀ g ∈ Subgroup.closure (A:Set f.Q), Commute (g*x*g⁻¹) y
  rich : ∀ D : Finset f.Q, D ⊆ ball A (m:ℝ) → D.card ≤ m →
    ∃ V : Finset f.Q, V ⊆ ball A 6 ∧ σ ≤ log (V.card:ℝ) ∧
      ∀ u ∈ V, ∀ g ∈ D, g*u*g⁻¹ ∈ T

theorem log_nat (n : ℕ) : 0 ≤ log (n:ℝ) := by
  by_cases e : n = 0
  · simp [e]
  · exact log_nonneg (Nat.one_le_cast.mpr (by omega))

omit [Group G] in
theorem pos_card {V : Finset G} (h : 0 < log (V.card:ℝ)) : 0 < V.card := by
  by_contra! no
  simp [Nat.eq_zero_of_le_zero no] at h

theorem word_mem {H : Subgroup G} {r : ℝ} (pos : 0 ≤ r) (sub : ∀ g ∈ A, g ∈ H)
    {x : G} (hx : x ∈ ball A r) : x ∈ H := by
  obtain ⟨w,letters,_,rfl⟩ := (mem_ball_iff pos).mp hx
  apply H.list_prod_mem
  intro y hy
  rcases letters y hy with h|h
  · exact sub y h
  · exact H.inv_mem_iff.mp (sub _ h)

end BabaiDiameter.LogLog.Records
