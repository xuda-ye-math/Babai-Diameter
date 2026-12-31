import BabaiDiameter.LogLog.PackingOrbitRelation

/-! Reveal point images successively. Each step costs the logarithm of
one orbit size under the subgroup fixing all earlier points. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Orbit
open Equiv Subgroup Depth.Normalizer Real Finset
variable {I : Type} [DecidableEq I] {D S T : Finset I}

theorem charge (v : Finset I → ℝ) (c : ℝ) (nn : 0 ≤ c) (sub : S ⊆ T)
    (step : ∀ D : Finset I, S ⊆ D → D ⊆ T → D ≠ T →
      ∃ x ∈ T, x ∉ D ∧ v D ≤ v (insert x D) + c) :
    v S ≤ v T + c*T.card := by
  classical
  let U := T.powerset.filter fun D => S ⊆ D ∧ v S ≤ v D + c*D.card
  have start : S ∈ U := mem_filter.mpr ⟨mem_powerset.mpr sub,Subset.refl _,
    le_add_of_nonneg_right (mul_nonneg nn (Nat.cast_nonneg _))⟩
  obtain ⟨D,mem,largest⟩ := exists_max_image U Finset.card ⟨_,start⟩
  obtain ⟨h,sd,bound⟩ := mem_filter.mp mem
  have dt := mem_powerset.mp h
  by_cases eq : D = T
  · exact eq ▸ bound
  obtain ⟨x,hx,out,next⟩ := step D sd dt eq
  have add : insert x D ∈ U := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx dt),
      sd.trans (subset_insert ..),?_⟩
    rw [card_insert_of_notMem out,Nat.cast_add,Nat.cast_one]
    linarith only [bound,next]
  have le := largest _ add
  rw [card_insert_of_notMem out] at le
  omega

variable [Fintype I] {K H : Subgroup (Perm I)} {r : ℕ} {x y z t : I}

def remaining (H : Subgroup (Perm I)) (D : Finset I) := log (Nat.card (hold H D))

theorem reveal (H : Subgroup (Perm I)) (D : Finset I) (x : I) :
    remaining H D = remaining H (insert x D) + log ((block (hold H D) x).ncard:ℝ) := by
  unfold remaining
  rw [hold_insert,log_block (hold H D) x,add_comm]

theorem rest (sub : H ≤ K) (T : Finset I)
    (small : ∀ z ∉ T, (block (hold K T) z).ncard ≤ 100) :
    remaining H T ≤ 100*(Fintype.card I:ℝ) := by
  have step : ∀ D : Finset I, T ⊆ D → D ⊆ univ → D ≠ univ →
      ∃ x ∈ univ, x ∉ D ∧ remaining H D ≤ remaining H (insert x D) + 100 := by
    intro D td _ ne
    obtain ⟨x,hu,out⟩ := not_subset.mp (fun h => ne (le_antisymm (subset_univ _) h))
    refine ⟨x,hu,out,?_⟩
    rw [reveal H D x]
    apply add_le_add_right
    have bound := (block_le (hold_mono sub td) x).trans (small x (fun e => out (td e)))
    have le : ((block (hold H D) x).ncard:ℝ) ≤ 100 := by exact_mod_cast bound
    linarith only [le,log_le_sub_one_of_pos (Nat.cast_pos.mpr (block_pos (hold H D) x))]
  have e := charge (remaining H) 100 (by norm_num) (subset_univ T) step
  have one : hold H univ = ⊥ :=
    bot_unique fun g h => mem_bot.mpr (Perm.ext fun x => h.2 x (mem_univ x))
  simpa only [remaining,one,Subgroup.card_bot,Nat.cast_one,log_one,zero_add,card_univ] using e

theorem next_point (h : H ≤ K) (known : x ∈ D) (edge : Near K r x y) :
    remaining H D ≤ remaining H (insert y D) + log r := by
  rw [reveal H D y]
  apply add_le_add_right
  apply log_le_log (Nat.cast_pos.mpr (block_pos _ _))
  exact Nat.cast_le.mpr ((block_le (hold_mono h (singleton_subset_iff.mpr known)) _).trans edge)

theorem three_points (h : H ≤ K) (known : x ∈ D)
    (a : Near K r x y) (b : Near K r y z) (c : Near K r z t) :
    remaining H D ≤ remaining H (insert t D) + 3*log r := by
  have e := next_point h known a
  have f := next_point h (mem_insert_self y D) b
  have g := next_point h (mem_insert_self z (insert y D)) c
  have sub : insert t D ⊆ insert t (insert z (insert y D)) :=
    insert_subset (mem_insert_self _ _) ((subset_insert y D).trans
      ((subset_insert z _).trans (subset_insert t _)))
  have less : remaining H (insert t (insert z (insert y D))) ≤ remaining H (insert t D) :=
    log_le (hold_mono le_rfl sub)
  linarith only [e,f,g,less]

end BabaiDiameter.LogLog.Packing.Orbit
