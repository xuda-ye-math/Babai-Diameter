import BabaiDiameter.Basic

set_option autoImplicit false

/-! Short normal generation and a noncommuting conjugate in a simple group. -/

namespace BabaiDiameter
open Vtlean.NonVN
open scoped commutatorElement
universe u
variable {G : Type u} [Group G]

/-- Use the symmetric word ball, so the generating set itself need not be symmetric. -/
def conjugates (S : Finset G) (E : Set G) (i : ℕ) : Set G :=
  {z | ∃ g ∈ ball S (i : ℝ), ∃ x ∈ E, g * x * g⁻¹ = z}

def stage (S : Finset G) (E : Set G) (i : ℕ) : Subgroup G :=
  Subgroup.closure (conjugates S E i)

variable {S : Finset G} {E : Set G} {i j : ℕ}

theorem stage_mono (h : i ≤ j) : stage S E i ≤ stage S E j := by
  apply Subgroup.closure_mono
  rintro z ⟨g, hg, x, hx, rfl⟩
  exact ⟨g, ball_mono (Nat.cast_le.mpr h) hg, x, hx, rfl⟩

theorem stage_le_normalClosure : stage S E i ≤ Subgroup.normalClosure E := by
  apply (Subgroup.closure_le _).mpr
  rintro z ⟨g, _, x, hx, rfl⟩
  exact Subgroup.Normal.conj_mem x (Subgroup.subset_normalClosure hx) g

theorem stage_stable (gen : Subgroup.closure (S : Set G) = ⊤)
    (h : stage S E (i+1) ≤ stage S E i) :
    stage S E i = Subgroup.normalClosure E := by
  let H := stage S E i
  have step (s : G) (hs : s ∈ ball S 1) : H ≤ H.comap (MulAut.conj s).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨g, hg, x, hx, rfl⟩
    change s * (g * x * g⁻¹) * s⁻¹ ∈ stage S E i
    apply h
    apply Subgroup.subset_closure
    have hsg := mem_ball_mul zero_le_one (Nat.cast_nonneg _) hs hg
    refine ⟨s * g, ?_, x, hx, by simp only [mul_inv_rev, mul_assoc]⟩
    rwa [Nat.cast_succ, add_comm]
  have norm : Subgroup.closure (S : Set G) ≤ Subgroup.normalizer (H : Set G) := by
    apply (Subgroup.closure_le _).mpr
    intro s hs
    have mem : s ∈ ball S 1 := subset_ball le_rfl hs
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    refine ⟨fun hy => step s mem hy, ?_⟩
    intro hy
    have rev : s⁻¹ * (s * y * s⁻¹) * (s⁻¹)⁻¹ ∈ H :=
      step s⁻¹ (mem_ball_inv mem) hy
    simpa [mul_assoc] using rev
  rw [gen] at norm
  have hnormal : H.Normal := ⟨fun z hz g =>
    (Subgroup.mem_normalizer_iff.mp (norm (Subgroup.mem_top g)) z).mp hz⟩
  apply le_antisymm stage_le_normalClosure
  change Subgroup.normalClosure E ≤ H
  apply Subgroup.normalClosure_le_normal
  intro x hx
  exact Subgroup.subset_closure (show x ∈ conjugates S E i from
    ⟨1, one_ball _ _, x, hx, by simp⟩)

variable [Finite G]

private theorem double_card {H K : Subgroup G} (h : H < K) :
    2 * Nat.card H ≤ Nat.card K := by
  obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le h.le
  have lt := Subgroup.card_lt_of_lt h
  have d2 : 2 ≤ d := by
    by_contra! h'
    interval_cases d <;> simp_all
  rw [hd, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ d2

theorem short_normal_generation (gen : Subgroup.closure (S : Set G) = ⊤)
    (E : Set G) {X : ℝ} (size : Real.log (Nat.card G : ℝ) ≤ X) :
    stage S E ⌈2 * X⌉₊ = Subgroup.normalClosure E := by
  let k := ⌈2 * X⌉₊
  by_contra ne
  have growth : ∀ i ≤ k+1, 2^i ≤ Nat.card (stage S E i) := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.card_pos
    | succ i ih =>
      intro hi
      have strict : stage S E i < stage S E (i+1) := by
        refine lt_of_le_not_ge (stage_mono (Nat.le_succ _)) ?_
        intro rev
        apply ne
        exact le_antisymm stage_le_normalClosure
          ((stage_stable gen rev).ge.trans (stage_mono (Nat.le_of_succ_le_succ hi)))
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (double_card strict)
  have hg := (growth (k+1) le_rfl).trans (Subgroup.card_le_card_group _)
  have hreal : (2:ℝ)^(k+1) ≤ (Nat.card G : ℝ) := by exact_mod_cast hg
  have hl := (Real.log_le_log (by positivity) hreal).trans size
  rw [Real.log_pow, Nat.cast_succ] at hl
  have hk : 2 * X ≤ (k : ℝ) := Nat.le_ceil _
  linarith [mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ (k : ℝ) + 1 by positivity)]

theorem short_noncommuting_conjugate [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
    (gen : Subgroup.closure (S : Set G) = ⊤) {X : ℝ} (size : Real.log (Nat.card G : ℝ) ≤ X)
    {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ g ∈ ball S (⌈2 * X⌉₊ : ℝ), ⁅x, g * y * g⁻¹⁆ ≠ 1 := by
  have top : Subgroup.normalClosure ({y} : Set G) = ⊤ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left
    intro eq
    have mem : y ∈ Subgroup.normalClosure ({y} : Set G) :=
      Subgroup.subset_normalClosure (Set.mem_singleton _)
    rw [eq] at mem
    exact hy (Subgroup.mem_bot.mp mem)
  by_contra! no
  have hc : x ∈ Subgroup.centralizer (conjugates S {y} ⌈2 * X⌉₊) := by
    apply Subgroup.mem_centralizer_iff_commutator_eq_one'.mpr
    rintro z ⟨g, hg, t, ht, rfl⟩
    rw [Set.mem_singleton_iff.mp ht]
    exact no _ hg
  rw [← Subgroup.centralizer_closure, show Subgroup.closure (conjugates S {y} ⌈2 * X⌉₊) = ⊤ from
    (short_normal_generation gen {y} size).trans top, Subgroup.coe_top, Subgroup.centralizer_univ] at hc
  have bot := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_right
    (fun h => na (Subgroup.center_eq_top_iff.mp h))
  rw [bot] at hc
  exact hx (Subgroup.mem_bot.mp hc)

end BabaiDiameter
