import BabaiDiameter.LogLog.ExcludePairs

/-! Excluding short abelian and soluble normal subgroups in a self-centralizing
residual. We first estimate normal generators and derived words uniformly. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Exclude
open Real Subgroup Layers
open scoped commutatorElement

variable {s : Scales} {e : Estimates} {G I : Type} [Group G] [Finite G]
  [Fintype I] [DecidableEq I] {V : BallSystem G} {M : G → Matrix I I ℂ}

structure Core (s : Scales) (V : BallSystem G) : Prop where
  short : Controlled V ((s.P:ℝ)^7) ⊤
  full : residual s.B (⊤ : Subgroup G) = ⊤
  cen : Subgroup.centralizer ((⊤ : Subgroup G) : Set G) = ⊥

theorem overhead_le (s : Scales) : overhead ((s.P:ℝ)^7) s.a.Y ≤ (s.P:ℝ)^9 := by
  apply (Length.cost_le (by linarith only [s.Y2]) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only [s.P_large] : (6:ℝ) ≤ s.P) s.Y_bound
      s.Yp.le s.Pp.le) (by positivity)).trans
  exact le_of_eq (by ring)

theorem commutator_cost {n : ℕ} (s : Scales) (lo : 10 ≤ n) :
    overhead ((s.P:ℝ)^7) s.a.Y + (2*(s.P:ℝ)^7 + 2*(s.P:ℝ)^n) ≤ (s.P:ℝ)^(n+5) := by
  apply le_trans _ (pow_le_pow_right₀ s.P1 (by omega : n+1 ≤ n+5))
  rw [pow_succ (s.P:ℝ) n]
  linarith only [overhead_le s,pow_le_pow_right₀ s.P1 (by omega : 9 ≤ n),
    pow_le_pow_right₀ s.P1 (by omega : 7 ≤ n),mul_le_mul_of_nonneg_left
      (by linarith only [s.P_large] : (5:ℝ) ≤ s.P) (pow_nonneg s.Pp.le n)]

theorem series_cost (s : Scales) :
    4^Length.total s.a.Y * ((s.P:ℝ)^40 + overhead ((s.P:ℝ)^7) s.a.Y) ≤ (s.P:ℝ)^45 := by
  have le := (overhead_le s).trans (pow_le_pow_right₀ s.P1 (by decide : 9 ≤ 40))
  have hn := overhead_nn (X:=s.a.Y) (by positivity : (0:ℝ) ≤ (s.P:ℝ)^7)
  apply (mul_le_mul (cap s) (add_le_add le_rfl le) (by positivity) s.Pp.le).trans
  apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 42 ≤ 45))
  linarith only [mul_le_mul_of_nonneg_right
    (by linarith only [s.P_large] : (2:ℝ) ≤ s.P) (pow_nonneg s.Pp.le 41)]

namespace Data
variable (h : Data s V M)
include h

theorem commutator {A B : Subgroup G} [A.Normal] [B.Normal] {n : ℕ}
    (gen : Controlled V ((s.P:ℝ)^7) ⊤) (lo : 10 ≤ n)
    (a : Controlled V ((s.P:ℝ)^7) A) (b : Controlled V ((s.P:ℝ)^n) B) :
    Controlled V ((s.P:ℝ)^(n+5)) ⁅A,B⁆ := by
  obtain ⟨S,gS,mS⟩ := a
  obtain ⟨T,gT,mT⟩ := b
  let E := {z : G | ∃ x ∈ S, ∃ y ∈ T, ⁅x,y⁆ = z}
  have eq : normalClosure E = ⁅A,B⁆ := by
    apply le_antisymm
    · apply normalClosure_le_normal
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact commutator_mem_commutator (gS.le (subset_closure hx)) (gT.le (subset_closure hy))
    · rw [← gS,← gT]
      exact Layers.test fun x hx y hy => subset_normalClosure ⟨x,hx,y,hy,rfl⟩
  rw [← eq]
  have g := h.generated (by positivity) gen
  apply Controlled.mono _ (commutator_cost s lo)
  apply g.closure_cost (by positivity)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact V.commutator (by positivity) (by positivity) (mS hx) (mT hy)

theorem abelian (r : Ready e s) (c : Core s V) {D : Subgroup G} [D.Normal]
    (comm : ⁅D,D⁆ = ⊥) (ctl : Controlled V ((s.P:ℝ)^45) D) : D = ⊥ := by
  have two : Two D := comm.le.trans bot_le
  obtain ⟨U,u,J,dec,a,σ,χ,w⟩ := Columns.setting h.chart D two
  let : Fintype J := Fintype.ofSurjective a w.onto
  have gen := h.generated h.chart.start (c.short.mono (pow_le_pow_right₀ s.P1 (by decide)))
  have le : (s.P:ℝ) ≤ ((s.P:ℝ)^3)^40 := by
    rw [← pow_mul]
    exact le_self_pow₀ s.P1 (by decide)
  obtain ⟨T,gT,fix⟩ := fixing r w (h.gap.basis u) h.size h.dim (Finset.Subset.refl _) gen.gen le
  rw [c.full] at gT
  obtain ⟨S,gS,sub⟩ := ctl.mono (pow_le_pow_right₀ s.P1 (by decide : 45 ≤ 50))
  apply bot_unique
  apply le_trans _ c.cen.le
  rw [← gS,← gT,centralizer_closure]
  apply (Subgroup.closure_le _).mpr
  intro x hx
  have dx : x ∈ D := gS.le (subset_closure hx)
  have ax : x ∈ Columns.axis D := ⟨dx,commutator_eq_bot_iff_le_centralizer.mp comm dx⟩
  have short : Blocks.Within V ((s.P:ℝ)^50) ((s.P:ℝ)^3) 0 x := by
    rw [Blocks.Within,pow_zero,mul_one]
    exact sub hx
  apply mem_centralizer_iff.mpr
  intro y hy
  exact w.toSystem.toAction.centralizes (fix y hy).1 (fix y hy).2 ax
    (h.chart.mono short (by decide))

theorem soluble (r : Ready e s) (c : Core s V) {D : Subgroup G} [D.Normal]
    [Group.IsSolvable D] (ctl : Controlled V ((s.P:ℝ)^40) D) : D = ⊥ := by
  have gen := h.generated (by positivity) c.short
  have vanish (i : ℕ) (le : i ≤ Length.total s.a.Y) (done : term D i = ⊥) : D = ⊥ := by
    induction i with
    | zero => exact done
    | succ i ih =>
      have li := (Nat.le_succ i).trans le
      exact ih li (h.abelian r c (D:=term D i) done
        (gen.bound (by positivity) ctl li (series_cost s)))
  exact vanish _ le_rfl (Length.end_subgroup h.size D)

end Data
end BabaiDiameter.LogLog.Exclude
