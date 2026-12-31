import BabaiDiameter.Foundations.Conjugates

/-! A bounded growth argument for orbit subgroups when the letters need not generate the group. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.OrbitTests
open Vtlean.NonVN Subgroup Real
variable {G : Type} [Group G] {S : Finset G} {A : Set G} {j L : ℕ}

theorem normalizes (stop : stage S A (j + 1) ≤ stage S A j) :
    closure (S : Set G) ≤ normalizer (stage S A j : Set G) := by
  let H := stage S A j
  have step (s : G) (hs : s ∈ ball S 1) : H ≤ H.comap (MulAut.conj s).toMonoidHom := by
    apply (closure_le _).mpr
    rintro _ ⟨g, hg, a, ha, rfl⟩
    change s * (g * a * g⁻¹) * s⁻¹ ∈ stage S A j
    apply stop
    apply Subgroup.subset_closure
    have inside : s * g ∈ ball S ((j + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_succ, add_comm]
      exact mem_ball_mul zero_le_one (Nat.cast_nonneg _) hs hg
    exact ⟨s * g, inside, a, ha, by group⟩
  apply (closure_le _).mpr
  intro s hs
  have mem : s ∈ ball S 1 := subset_ball le_rfl hs
  apply mem_normalizer_iff.mpr
  intro x
  refine ⟨fun hx => step s mem hx, ?_⟩
  intro hx
  have rev : s⁻¹ * (s * x * s⁻¹) * (s⁻¹)⁻¹ ∈ H := step s⁻¹ (mem_ball_inv mem) hx
  rwa [show s⁻¹ * (s * x * s⁻¹) * (s⁻¹)⁻¹ = x by group] at rev

variable [Finite G]

theorem growth {H K : Subgroup G} (lt : H < K) : 2 * Nat.card H ≤ Nat.card K := by
  obtain ⟨d, eq⟩ := Subgroup.card_dvd_of_le lt.le
  have strict := Subgroup.card_lt_of_lt lt
  rw [eq] at strict ⊢
  have hi : 2 ≤ d := by
    by_contra! small
    have bound := Nat.mul_le_mul_left (Nat.card H) (show d ≤ 1 by omega)
    rw [mul_one] at bound
    exact strict.not_ge bound
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hi

theorem stops (S : Finset G) (A : Set G) (size : log (Nat.card G) < L * log 2) :
    ∃ i < L, stage S A (i + 1) ≤ stage S A i := by
  by_contra! no
  have high (n : ℕ) (le : n ≤ L) : 2 ^ n ≤ Nat.card (stage S A n) := by
    induction n with
    | zero => exact Nat.card_pos
    | succ n ih =>
      have lt : stage S A n < stage S A (n + 1) :=
        lt_of_le_not_ge (stage_mono (Nat.le_succ n)) (no n le)
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (growth lt)
  have le := (high L le_rfl).trans (Subgroup.card_le_card_group _)
  have cost := log_le_log (by positivity : (0 : ℝ) < 2 ^ L)
    (by exact_mod_cast le : (2 : ℝ) ^ L ≤ Nat.card G)
  rw [log_pow] at cost
  exact size.not_ge cost

theorem full {y : G} (size : log (Nat.card G) < L * log 2)
    (inside : ∀ a ∈ A, ∀ g ∈ ball S (L : ℝ), Commute y (g * a * g⁻¹)) :
    ∀ a ∈ A, ∀ g ∈ closure (S : Set G), Commute y (g * a * g⁻¹) := by
  have cent : y ∈ centralizer (stage S A L : Set G) := by
    rw [stage, centralizer_closure, mem_centralizer_iff]
    rintro _ ⟨g, hg, a, ha, rfl⟩
    exact (inside _ ha _ hg).eq.symm
  obtain ⟨j, lt, stop⟩ := stops S A size
  intro a ha g hg
  have mem : a ∈ stage S A j := Subgroup.subset_closure
    (show a ∈ conjugates S A j from ⟨1, one_ball _ _, a, ha, by simp⟩)
  have good := (mem_normalizer_iff.mp (normalizes stop hg) a).mp mem
  exact (mem_centralizer_iff.mp cent _ (stage_mono lt.le good)).symm

end BabaiDiameter.LogLog.OrbitTests
