import BabaiDiameter.LogLog.Descent
import BabaiDiameter.LogLog.FrameGeneration

/-! One chain test controls both residual width and transitions with
witnesses, including witnesses on intermediate layers. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

variable {G : Type*} [Group G] {A : Set G} {n m : ℕ}

def Drops (A : Set G) (n : ℕ) : Prop :=
  ∃ a b : Fin n → G, (∀ i, a i ∈ A ∧ b i ∈ A) ∧
    (∀ i, ¬ Commute (a i) (b i)) ∧ ∀ i j, i < j → Commute (a i) (b j)

def ShortChains (A : Set G) (m : ℕ) := ¬ Drops A m

theorem Drops.limit (d : Drops A n) (s : ShortChains A m) : n < m := by
  by_contra! h
  apply s
  obtain ⟨a,b,w,k,e⟩ := d
  exact ⟨a ∘ Fin.castLE h,b ∘ Fin.castLE h,fun i => w _,fun i => k _,fun i j t => e _ _ t⟩

theorem Tests.drops (t : Tests A n) : Drops A n := by
  obtain ⟨a,b,w,k⟩ := t
  exact ⟨a,b,w,fun i h => (k i i).mp h rfl,fun i j h => (k i j).mpr h.ne⟩

namespace Scales
variable (s : Scales)

abbrev original := wordBalls s.a.A
abbrev region := s.original.sets ((s.P:ℝ)^100)
def Chains (m : ℕ) := ShortChains (s.region:Set s.a.G) m ∧
  ∀ f : Frame s, ShortChains (f.V.sets ((s.P:ℝ)^100) : Set f.Q) m

end Scales

variable {s : Scales}
namespace Frame
variable (f : Frame s)

theorem w_bound (h : s.Chains m) : f.w < m :=
  ((attained f.tests).mono (B:=(s.region:Set s.a.G))
    (fun _ hx => s.original.mono (pow_le_pow_right₀ s.P1 (by decide)) hx.2)).drops.limit h.1

theorem w_pos (e : Estimates) (hn : (e.n:ℝ) ≤ s.q) : 1 ≤ f.w :=
  width_pos f.reduced.nonzero (deep_residual _ _).perfect (f.control e hn)

def Strict (g : Frame s) : Prop :=
  ∃ a ∈ s.region, ∃ b ∈ s.region, b ∈ f.D ∧ ¬ Commute a b ∧
    a ∈ Subgroup.centralizer (g.D : Set s.a.G)

def Observes (g : Frame s) (z : f.Q) : Prop :=
  ∀ d : f.H, d.val ∈ g.D → Commute z (f.view.q d)

theorem pull {g : Frame s} (h : g.H ≤ f.H) (a : f.H)
    (seen : f.Observes g (f.view.q a)) :
    a.val ∈ Subgroup.centralizer (g.D : Set s.a.G) := by
  apply central_perfect (deep_residual _ _).perfect (residual_mono s.B h)
    (residual_normalizer _ _ (le_normalizer a.property))
  intro y hy
  let d : f.H := ⟨y,h (residual_le s.B _ hy)⟩
  apply (f.reduced.kill (g:=⁅a,d⁆)).mp
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact (seen d hy).eq

theorem witness (e : Estimates) (hn : (e.n:ℝ) ≤ s.q)
    {g k : Frame s} (upper : f.H ≤ k.H) (lower : g.H ≤ f.H) {z : f.Q}
    (short : z ∈ f.V.sets ((s.P:ℝ)^100)) (nz : z ≠ 1) (obs : f.Observes g z) :
    k.Strict g := by
  obtain ⟨a,ha,rfl⟩ := f.view.mem_balls.mp short
  have no := mt f.reduced.kill.mpr nz
  obtain ⟨T,gen,sub⟩ := f.control e hn
  change a.val ∉ Subgroup.centralizer (f.D:Set s.a.G) at no
  rw [← gen,centralizer_closure] at no
  rw [mem_centralizer_iff] at no
  push Not at no
  obtain ⟨b,hb,bad⟩ := no
  refine ⟨a,ha,b,s.original.mono (pow_le_pow_right₀ s.P1 (by decide)) (sub hb),
    residual_mono s.B upper (gen.le (subset_closure hb)),fun h => bad h.eq.symm,f.pull lower a obs⟩

end Frame
end BabaiDiameter.LogLog
