import BabaiDiameter.LogLog.LocalVisibleVolume
import BabaiDiameter.LogLog.LocalLift

/-! Inside the simultaneous kernel, short commutators centralize the chosen
layer. Local mixing on the derived subgroup of the resulting central extension
makes every element short. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.LocalVisible
open Real Subgroup Sections Detection Blocks Phases
open scoped commutatorElement
variable {G P : Type} [Group G] [Group P] [Finite G] {q : G →* P} {V : BallSystem G}
  {W D : Subgroup G} {s Y : ℝ} {A : Subgroup P}

theorem derived_short (sn : 0 ≤ s) (large : 100 ≤ Y)
    (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y)
    (c : Central q W) (lifts : Short V q (W.map q) W (s*Y^20*Y^3))
    (perf : Group.IsPerfect (W.map q)) : ∀ x ∈ ⁅W,W⁆, x ∈ V.sets (s*Y^26) := by
  let : Fintype W := Fintype.ofFinite _
  let H := ⁅W,W⁆.subgroupOf W
  have sub : ⁅W,W⁆ ≤ W := W.commutator_le_self
  have im : H.map W.subtype = ⁅W,W⁆ := map_subgroupOf_eq_of_le sub
  have := c.tighten perf
  have : Group.IsPerfect H := by
    apply Subgroup.isPerfect_iff.mpr
    apply map_subtype_inj.mp
    rw [Subgroup.map_commutator,im,Subgroup.commutator_eq_self]
  have one : 1 ≤ Y := by linarith
  have room : s*Y^20*Y^3*Y^2 ≤ s*Y^26 := by
    rw [show s*Y^20*Y^3*Y^2 = s*Y^25 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide)) sn
  have size := restrict_volume (H:=W) (by positivity)
    (room.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide : 26 ≤ 50)) sn)) vol
  have short (x : H) : ∃ u ∈ (V.restrict W).sets (s*Y^20*Y^3),
      (q.comp W.subtype) u = (q.comp W.subtype) x.val := by
    obtain ⟨u,hu,m,e⟩ := lifts _ ⟨x.val.val,x.val.property,rfl⟩
    exact ⟨⟨u,m⟩,V.mem_restrict.mpr hu,e⟩
  have all := local_central_cover H (by positivity) large size c.restricted short
  intro x hx
  exact V.mono room (V.mem_restrict.mp (all ⟨x,sub hx⟩ hx))

theorem cover [Finite P] [Group.IsPerfect A] (sn : 0 ≤ s) (large : 100 ≤ Y)
    (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y) (size : log (Nat.card P) ≤ Y)
    (capture : Captured V s Y q D)
    (h : Witness V q A (centralizer (D : Set G)) (s*Y^20)) :
    ∃ M : Subgroup G, M ≤ centralizer (D : Set G) ∧ Cover V q A (s*Y^26) M := by
  have le : 16 ≤ Y := by linarith
  have small := (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr A.card_le_card_group)).trans size
  have lifts := h.short (by positivity) small le le_rfl
  have safe : ∀ x ∈ V.sets (3*(s*Y^20*Y^3)), x ∈ centralizer (D : Set G) → q x = 1 →
      x ∈ centralizer (centralizer (D : Set G) : Set G) := by
    intro x hx m e
    have d := capture x (V.mono (safe_radius sn le) hx) (MonoidHom.mem_ker.mpr e) m
    exact mem_centralizer_iff.mpr fun y hy => (mem_centralizer_iff.mp hy x d).symm
  obtain ⟨W,sub,im,l,c⟩ := retain lifts (by positivity) safe
  have perf : Group.IsPerfect (W.map q) := im.symm ▸ ‹Group.IsPerfect A›
  exact ⟨⁅W,W⁆,W.commutator_le_self.trans sub,
    by rw [Subgroup.map_commutator,im,Subgroup.commutator_eq_self],
    c.tighten perf,c.mono W.commutator_le_self,
    derived_short sn large vol c (by rw [im]; exact l) perf⟩

variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
  {M : G → Matrix I I ℂ} {e : I → J} {σ : G → Equiv.Perm J}
  {χ : J → G → ℂˣ} {E R : Set G}

theorem residual [D.Normal] [Finite P] [Group.IsPerfect A]
    (h : Columns.Setting V s Y D M e σ χ) (w : Columns.Common V s Y D χ E R)
    (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y) (size : log (Nat.card P) ≤ Y)
    (gen : Layers.Controlled V (s*Y^40) D) (capture : Captured V s Y q D)
    (lift : ∀ z ∈ A, ∃ x, Fixed V s Y σ 20 x ∧ w.action h x = 1 ∧ q x = z) :
    ∃ W : Subgroup G, W ≤ centralizer (D : Set G) ∧ Cover V q A (s*Y^26) W := by
  let K := {x | Fixed V s Y σ 50 x ∧ w.action h x = 1}
  apply cover h.chart.start (by linarith only [h.chart.large]) vol size capture
  apply Sections.witness (S:=K) (w.generates gen)
  · intro z hz
    obtain ⟨x,p,t,r⟩ := lift z hz
    exact ⟨x,p.1,⟨⟨h.chart.mono p.1 (by decide),p.2⟩,t⟩,r⟩
  · exact fun _ hx _ c => w.kernel h gen hx.1 hx.2 c
  · exact fun _ hx _ hy _ c => w.kernel_comm h gen hy.1 hy.2 c hx.1

end BabaiDiameter.LogLog.LocalVisible
