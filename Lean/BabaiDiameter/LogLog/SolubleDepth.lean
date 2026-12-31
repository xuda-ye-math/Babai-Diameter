import BabaiDiameter.LogLog.SolubleFiltration

/-! The order-independent derived length bound for faithful linear actions. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Filtration

open Module Submodule Eigen Real
variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
  [Finite G] [Group.IsSolvable G] [IsAlgClosed K] [FiniteDimensional K V]
  (ρ : G →* (V ≃ₗ[K] V))

private theorem prior (x : ℝ) : Length.Prior x :=
  fun _ _ _ _ _ => Length.soluble

theorem strict {x : ℝ} (fit : (finrank K V : ℝ) ≤ 1+2*x) {E : Submodule K V}
    (h : Invariant ρ E) (ne : E ≠ ⊤) :
    E < lift ρ (Subgroup.derivedSeries G (Length.phase x)) E := by
  let σ := factor ρ h
  have : Nontrivial (V ⧸ E) := Submodule.Quotient.nontrivial_iff.mpr ne
  have st : Invariant σ ⊤ := invariant_of _ fun _ _ _ => mem_top
  obtain ⟨U,_,nz,t,irr⟩ := Eigen.minimal σ top_ne_bot st
  have : Nontrivial U := U.nontrivial_iff_ne_bot.mpr nz
  have size : (finrank K U:ℝ) ≤ 1+2*x :=
    (Nat.cast_le.mpr (U.finrank_le.trans E.finrank_quotient_le)).trans fit
  have k := Eigen.linear (prior x) size irr
  obtain ⟨y,hy,ny⟩ := U.ne_bot_iff.mp nz
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective E y
  refine (le_lift ρ _ h).lt_of_not_ge ?_
  intro le
  apply ny
  apply (Submodule.Quotient.mk_eq_zero E).mpr
  apply le
  intro g hg
  have eq := MonoidHom.mem_ker.mp (k hg)
  have v' : σ g (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := by
    rw [← onSpace_apply σ t g (⟨_,hy⟩ : U),eq]
    rfl
  exact (Submodule.Quotient.eq E).mp v'

theorem dimension {x : ℝ} (fit : (finrank K V : ℝ) ≤ 1+2*x) (n : ℕ)
    (ne : layer ρ (Subgroup.derivedSeries G (Length.phase x)) n ≠ ⊤) :
    n ≤ finrank K (layer ρ (Subgroup.derivedSeries G (Length.phase x)) n) := by
  let D := Subgroup.derivedSeries G (Length.phase x)
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have prev : layer ρ D n ≠ ⊤ := by
      intro e
      exact ne (top_unique (e.ge.trans (mono ρ D (Nat.le_succ n))))
    exact lt_of_le_of_lt (ih prev) (Submodule.finrank_lt_finrank_of_lt
      (strict ρ fit (stable ρ D n) prev))

theorem depth {x : ℝ} (nn : 0 ≤ x) (fit : (finrank K V : ℝ) ≤ 2*x)
    (inj : Function.Injective ρ) : Subgroup.derivedSeries G (Length.total x) = ⊥ := by
  let i := Length.phase x
  let j := Length.rest x
  let D := Subgroup.derivedSeries G i
  have all : layer ρ D (0 + 2^j) = ⊤ := by
    by_contra ne
    have dim := (dimension ρ (show (finrank K V:ℝ) ≤ 1+2*x by linarith) _ ne).trans
      (Submodule.finrank_le _)
    rw [zero_add] at dim
    have le : (2:ℝ)^j ≤ finrank K V := by exact_mod_cast dim
    linarith only [fit,(Length.rest_fit nn).trans le]
  apply Length.later _ (Length.budget_fit nn)
  apply bot_unique
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply inj
  rw [map_one]
  apply LinearEquiv.ext
  intro v
  have low : ρ g v - v ∈ (⊥ : Submodule K V) :=
    displacement ρ i j 0 hg v (by rw [all]; exact mem_top)
  exact sub_eq_zero.mp low

theorem total_bound {d : ℕ} (pos : 1 ≤ d) :
    Length.total d ≤ ⌈(10^9:ℝ)*log (2*(d:ℝ))⌉₊ := by
  have dp : (1:ℝ) ≤ d := by exact_mod_cast pos
  have loglo := Vtlean.NonVN.half_le_log_two.trans
    (log_le_log (by norm_num) (show 2 ≤ 2*(d:ℝ) by linarith))
  have h := log_le_log (by positivity) (show 1+(d:ℝ) ≤ 2*d by linarith)
  have nn : 0 ≤ log (1+(d:ℝ)) := log_nonneg (by linarith)
  unfold Length.total
  rw [← Nat.cast_le (α:=ℝ)]
  exact (Nat.floor_le (by positivity)).trans ((by linarith only [h,loglo] :
    (10:ℝ)^6 * (1 + log (1 + d)) ≤ 10^9 * log (2*(d:ℝ))).trans (Nat.le_ceil _))

end BabaiDiameter.LogLog.Filtration
