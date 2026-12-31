import BabaiDiameter.LogLog.ExcludeReady

/-! The same local chart works on the whole quotient and on its subgroups.
The global order bound pays for soluble kernels and for normal generation. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Exclude
open Real Layers
variable {s : Scales} {e : Estimates} {G I : Type} [Group G] [Finite G]
  [Fintype I] [DecidableEq I] {V : BallSystem G} {M : G → Matrix I I ℂ}

theorem high (s : Scales) : 16 ≤ (s.a.Y:ℝ) ∧ 2 ≤ log (s.a.Y:ℝ) := by
  have large : 16 ≤ log (s.a.Y:ℝ) := by
    rw [s.logY]
    linarith only [s.W_large,mul_le_mul_of_nonneg_left log_two_gt_d9.le s.Wp.le]
  constructor <;> linarith only [large,log_le_sub_one_of_pos s.Yp]

theorem cap (s : Scales) : (4:ℝ)^Length.total s.a.Y ≤ s.P := by
  apply (Length.polynomial (by linarith only [s.Y2]) (high s).2).trans
  exact s.Y_power (by push_cast; linarith only [s.ℓ_large])

theorem dim_le {d : ℝ} (one : 1 ≤ d) (dim : log (2*d) ≤ s.q^2*s.W) : d ≤ (s.P:ℝ) := by
  have h := Moving.room (n:=1) one dim (by simpa using s.q1)
  rw [pow_one] at h
  linarith only [one,h]

theorem precision (s : Scales) {m n : ℕ} (le : m ≤ n) :
    1/(s.P:ℝ)^n ≤ 1/(s.P:ℝ)^m :=
  one_div_le_one_div_of_le (pow_pos s.Pp m) (pow_le_pow_right₀ s.P1 le)

structure Data (s : Scales) (V : BallSystem G) (M : G → Matrix I I ℂ) : Prop where
  size : log (Nat.card G) ≤ s.a.Y
  dim : log (2*(Fintype.card I:ℝ)) ≤ s.q^2*s.W
  chart : Blocks.Chart V ((s.P:ℝ)^50) ((s.P:ℝ)^3) M
  gap : Detection.Lower V ((s.P:ℝ)^50) ((s.P:ℝ)^3) M (Fintype.card I)

omit [Finite G] in
theorem data (sz : log (Nat.card G) ≤ s.a.Y)
    (dim : log (2*(Fintype.card I:ℝ)) ≤ s.q^2*s.W)
    (model : LocalModel (V.sets ((s.P:ℝ)^10000)) (1/(s.P:ℝ)^10000) M)
    (sep : Separated (V.sets ((s.P:ℝ)^10000)) (1/20000) M)
    (two : 2 ≤ Fintype.card I)
    (gap : ∀ g ∈ V.sets ((s.P:ℝ)^10000), g ≠ 1 →
      (Fintype.card I:ℝ) ≤ (M g - 1).frobeniusNorm^2) : Data s V M := by
  have large := le_self_pow₀ s.P1 (by decide : (3:ℕ) ≠ 0)
  have small := dim_le (Nat.one_le_cast.mpr (by omega : 1 ≤ Fintype.card I)) dim
  have sub : V.sets ((s.P:ℝ)^50*((s.P:ℝ)^3)^300) ⊆ V.sets ((s.P:ℝ)^10000) := by
    apply V.mono
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ s.P1 (by decide)
  have prec : 1/(s.P:ℝ)^10000 ≤ Diagonal.tiny ((s.P:ℝ)^3) 1000 := by
    unfold Diagonal.tiny
    rw [← pow_mul]
    exact precision s (by decide)
  have h : Blocks.Chart V ((s.P:ℝ)^50) ((s.P:ℝ)^3) M :=
    ⟨s.P_large.trans large,by positivity,small.trans large,
      model.restrict sub (V.one (by positivity)) (fun _ hx => V.inv hx) prec,
      fun x hx => sep x (sub hx)⟩
  exact ⟨sz,dim,h,by exact_mod_cast two,fun x hx => gap x (sub (h.mono hx (by decide)))⟩

namespace Data
variable (h : Data s V M)
include h

theorem restrict (A : Subgroup G) [Fintype A] :
    Data s (V.restrict A) (fun x => M x.val) :=
  ⟨Retention.restrict_size A h.size,h.dim,h.chart.restrict A,h.gap.restrict A⟩

omit [Finite G] in
theorem generated {r : ℝ} (pos : 0 ≤ r) (ctl : Controlled V r ⊤) :
    Generating V (V.sets r) r s.a.Y := by
  obtain ⟨A,eq,sub⟩ := ctl
  exact ⟨h.size,pos,Finset.Subset.refl _,top_unique (eq.ge.trans (Subgroup.closure_mono sub))⟩

theorem residual_short (r : Ready e s) (ctl : Controlled V ((s.P:ℝ)^6) ⊤) :
    Controlled V ((s.P:ℝ)^7) (residual s.B (⊤ : Subgroup G)) := by
  have g := h.generated (pow_nonneg s.Pp.le 6) ctl
  rw [s.B_eq]
  exact (e.generate s.Y2 g).1.mono
    (s.wide_generation r.lifts)

theorem quotient (r : Ready e s) (J : Subgroup G)
    (t : (Small s.B J ∧ Controlled V ((s.P:ℝ)^35) J) ∨
      ∀ x ∈ J, x ∈ V.sets ((s.P:ℝ)^30)) :
    ∃ R : Subgroup J, ∃ _ : R.Normal, Group.IsSolvable R ∧ Socle.Reduced (J ⧸ R) ∧
      log (Nat.card (MulAut (J ⧸ R))) ≤ s.B ∧ Small s.B J := by
  let : Fintype J := Fintype.ofFinite _
  let : Nonempty I := h.chart.model.dimension
  obtain ⟨R,n,sol,red⟩ := Socle.radical J
  let φ := QuotientGroup.mk' R
  have onto : Function.Surjective φ := QuotientGroup.mk'_surjective R
  have : Group.IsSolvable φ.ker := (QuotientGroup.ker_mk' R).symm ▸ sol
  have lifts : ∀ z ∈ Socle.soc (J ⧸ R), ∃ y ∈ (V.restrict J).sets ((s.P:ℝ)^50), φ y = z := by
    intro z hz
    rcases t with ⟨sm,ctl⟩|all
    · have small := (small_top.mpr sm).onto φ onto
      rw [s.B_eq] at small
      have gen := Retention.restrict_gen ctl (by positivity) h.size
      obtain ⟨y,hy,eq⟩ := (e.generate s.Y2 gen).2 φ onto red small z hz
      have le : (s.P:ℝ)^35 * (s.a.Y:ℝ)^e.n ≤ (s.P:ℝ)^50 := by
        apply (mul_le_mul_of_nonneg_left (s.Y_power (r.lifts.trans s.q_le)) (by positivity)).trans
        rw [← pow_succ]
        exact pow_le_pow_right₀ s.P1 (by decide)
      exact ⟨y,(V.restrict J).mono le hy,eq⟩
    · obtain ⟨y,eq⟩ := onto z
      exact ⟨y,V.mem_restrict.mpr (V.mono (pow_le_pow_right₀ s.P1 (by decide))
        (all y.val y.property)),eq⟩
  have a := h.restrict J
  have le := le_self_pow₀ s.P1 (by decide : (3:ℕ) ≠ 0)
  have cost := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
    (Length.total_mono (Layers.card_log _) a.size)).trans ((cap s).trans le)
  have dg : (Fintype.card I:ℝ) ≤ 10^5*(Fintype.card I:ℝ) := by
    linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  obtain ⟨bound,sm⟩ := radical_small e r.degree r.outer a.chart
    (a.size.trans (s.Y_bound.trans le)) a.gap φ onto red lifts cost dg a.dim
  refine ⟨R,n,sol,red,bound,small_top.mp (small_extension φ ?_ ?_)⟩
  · rwa [Subgroup.map_top_of_surjective _ onto]
  · rw [top_inf_eq]
    exact small_solvable _ _

end Data
end BabaiDiameter.LogLog.Exclude
