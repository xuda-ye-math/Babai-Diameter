import BabaiDiameter.LogLog.ExcludeGeneration
import BabaiDiameter.LogLog.Moving

/-! A common lower bound on the scale parameter pays for the movement
test and generation in every group of pairs at the original cutoff. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Exclude
open Real Layers

structure Ready (e : Estimates) (s : Scales) : Prop where
  degree : e.C ≤ s.q
  outer : (e.b:ℝ) ≤ s.q
  lifts : (e.n:ℝ) ≤ s.q
  move : ∀ {I L : Type} [Fintype I] [Nonempty I] [Group L] [Finite L]
    (p : L →* Equiv.Perm I), Function.Injective p → log (2*Fintype.card I) ≤ s.q^2*s.W →
    ∀ (V : BallSystem L) (S : Finset L), S ⊆ V.sets 1 → Subgroup.closure (S:Set L) = ⊤ →
    (∀ g ∈ V.sets s.P, g ≠ 1 → (Fintype.card I:ℝ) ≤ 8*↑(Nat.card {i:I // p g i ≠ i})) →
    Small s.B (⊤ : Subgroup L)
  control : ∀ {G : Type} [Group G] [Finite G] {V : BallSystem G} {S : Finset G} {A : ℝ},
    (s.a.Y:ℝ) ≤ A → log A ≤ s.q^2*s.W → Generating V S 1 (A^11) →
    Controlled V s.P (residual s.B (⊤ : Subgroup G))

theorem cutoff {s : Scales} {X : ℝ} (le : (s.a.Y:ℝ) ≤ X) : s.B ≤ factorLimit X := by
  rw [s.B_eq,factorLimit,factorLimit]
  have p : 0 < log 2 := log_pos (by norm_num)
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow
    (div_nonneg (log_nonneg (by linarith only [s.Y2])) p.le)
    (div_le_div_of_nonneg_right (log_le_log s.Yp le) p.le) (by norm_num)) p.le

theorem sufficient (e : Estimates) : ∃ k : ℕ, ∀ {s : Scales}, (k:ℝ) ≤ s.q → Ready e s := by
  obtain ⟨m,mv⟩ := moving_points e
  obtain ⟨n,gen⟩ := generalized_generation e.degree e.large e.outer
  let k := ⌈e.C⌉₊ + e.b + e.n + m + 11*n
  refine ⟨k,?_⟩
  intro s high
  have paid {i : ℕ} (h : i ≤ k) : (i:ℝ) ≤ s.q := (Nat.cast_le.mpr h).trans high
  unfold k at paid
  refine ⟨(Nat.le_ceil _).trans (paid (by omega)),paid (by omega),paid (by omega),
    mv (paid (by omega)),?_⟩
  intro G _ _ V S A small size g
  have one : 1 ≤ A := by linarith only [small,s.Y2]
  have le := small.trans (le_self_pow₀ one (by decide : (11:ℕ) ≠ 0))
  have ctl := gen (s.Y2.trans le) g s.B (cutoff le)
  apply ctl.mono
  rw [one_mul,← pow_mul]
  have eq : 2*(A/2) = A := by ring
  simpa only [eq] using Moving.room (d:=A/2) (by linarith only [s.Y2,small])
    (by rwa [eq]) (paid (i:=11*n) (by omega))

end BabaiDiameter.LogLog.Exclude
