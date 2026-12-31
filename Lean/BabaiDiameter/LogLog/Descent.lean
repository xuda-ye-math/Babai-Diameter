import BabaiDiameter.LogLog.Stage

/-! Nested frames track subgroup and kernel inclusions in opposite
directions. This also handles the composite of several projections. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Subgroup Layers Matrix
open scoped Classical

variable {s : Scales}

namespace Frame
variable {f g k : Frame s}

structure Below (g f : Frame s) : Prop where
  sub : g.H ≤ f.H
  ker : f.view.N ≤ g.view.N

theorem Below.trans (l : k.Below g) (h : g.Below f) : k.Below f :=
  ⟨l.sub.trans h.sub,h.ker.trans l.ker⟩

theorem Below.refl (f : Frame s) : f.Below f := ⟨le_rfl,le_rfl⟩

theorem Below.width (h : g.Below f) : g.w ≤ f.w := g.w_mono h.sub

theorem auxiliary {L : Subgroup f.Q} (ctl : Controlled f.V ((s.P:ℝ)^6) L)
    (big : ¬ Small s.B L) :
    ∃ g : Frame s, View.Passage s.B f.view g.view L := by
  let K := f.view.inverse L
  let T := K ⧸ Subgroup.centralizer (residual s.B (⊤ : Subgroup K) : Set K)
  let p := View.passage f.reduced L
  let _ : Fintype T := Fintype.ofFinite _
  have nt : Nontrivial T := by
    by_contra! no
    apply big
    apply small_top.mp
    apply p.small_ker.subgroup
    intro z _
    exact MonoidHom.mem_ker.mpr (Subsingleton.elim (α:=T) _ _)
  exact ⟨⟨T,View.canonical K s.B,p.after,f.pass p ctl⟩,p⟩

theorem descend {L : Subgroup f.Q} (ctl : Controlled f.V s.short L)
    (big : ¬ Small s.B L) :
    ∃ g : Frame s, View.Passage s.B f.view g.view L :=
  auxiliary (ctl.mono s.short_le_six) big

end Frame

theorem View.Passage.below {f g : Frame s} {L : Subgroup f.Q}
    (p : View.Passage s.B f.view g.view L) : g.Below f := ⟨p.sub,p.kernel⟩

namespace Stage
variable (x : Stage s) {g : Frame s} (h : g.Below x.f)
  (w : x.f.I → ℝ) {t : ℝ} (tp : 0 < t) {A : Finset g.Q} (good : Admissible A)

def Liftable (h : g.Below x.f) (w : x.f.I → ℝ) (t : ℝ) (A : Finset g.Q) : Prop :=
  ∀ z ∈ A, ∃ u : g.H, g.view.q u = z ∧
    motion (x.f.view.action (x.f.view.q (inclusion h.sub u))) w ≤ t

variable (lift : x.Liftable h w t A)
include tp good lift in
def transfer : Stage s where
  f := g
  p := fibre (x.f.view.project g.view h.ker) (x.r • w)
  r := x.r*t
  rp := mul_pos x.rp tp
  A := A
  good := good
  move := by
    intro z hz
    obtain ⟨u,rfl,b⟩ := lift _ hz
    apply (x.f.view.lower_motion g.view h.ker (inclusion h.sub u) u rfl _).trans
    rw [motion.smul,abs_of_pos x.rp]
    exact mul_le_mul_of_nonneg_left b x.rp.le

theorem transfer_cost (cut : Cutoff s.a.A s.P) :
    (x.transfer h w tp good lift).δ cut ≤ x.δ cut + x.r*l2Norm (w - x.v) :=
  x.f.view.transfer g.view h.ker x.rp cut.v x.p w

theorem transfer_static (cut : Cutoff s.a.A s.P) (lift : x.Liftable h x.v t A) :
    (x.transfer h x.v tp good lift).δ cut ≤ x.δ cut := by
  simpa only [sub_self,l2Norm_zero,mul_zero,add_zero] using
    x.transfer_cost h x.v tp good lift cut

theorem passage_lift {L : Subgroup x.f.Q} (p : View.Passage s.B x.f.view g.view L)
    (cover : ∀ z ∈ A, ∃ u : L, p.ρ u = z ∧ u.val ∈ (motionBalls x.f.view.action w).sets t) :
    x.Liftable p.below w t A := by
  intro z hz
  obtain ⟨u,rfl,hu⟩ := cover _ hz
  obtain ⟨y,rfl⟩ := p.prior_onto u
  exact ⟨y,(p.lift y).symm,mem_motion.mp hu⟩

end Stage
end BabaiDiameter.LogLog
