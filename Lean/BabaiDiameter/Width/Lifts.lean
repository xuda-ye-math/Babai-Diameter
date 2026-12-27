import BabaiDiameter.Width.Support
import BabaiDiameter.Lifts.Quotient

/-! Tracking a law through short lifts into successive derived groups. -/
set_option autoImplicit false
namespace BabaiDiameter.Width
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P : Type*} [Group G] [Group H] [Group P] {μ ν : Law G} {s r t X Y : ℝ}

def Through (V : BallSystem H) (p : H →* P) (e : G →* P) (D : Subgroup H)
    (s : ℝ) (μ : Law G) : Prop :=
  ∀ x ∈ μ.support, ∃ y ∈ V.sets s, y ∈ D ∧ p y = e x

variable {V : BallSystem H} {p : H →* P} {e : G →* P} {D : Subgroup H}

theorem Through.mono (a : Through V p e D s μ) (le : s ≤ t) : Through V p e D t μ := by
  intro x hx
  obtain ⟨u,hu,k,t⟩ := a x hx
  exact ⟨u,V.mono le hu,k,t⟩

theorem Through.product (a : Through V p e D s μ) (b : Through V p e D t ν)
    (sn : 0 ≤ s) (tn : 0 ≤ t) : Through V p e D (s+t) (convolve μ ν) := by
  intro z hz
  obtain ⟨x,hx,hm⟩ := Law.mem_support_bind.mp hz
  obtain ⟨y,hy,rfl⟩ := Law.mem_support_map.mp hm
  obtain ⟨u,hu,i,f⟩ := a x hx
  obtain ⟨v,hv,j,g⟩ := b y hy
  exact ⟨u*v,V.mul sn tn hu hv,D.mul_mem i j,by rw [map_mul,map_mul,f,g]⟩

theorem Through.next (a : Through V p e D s μ) (sn : 0 ≤ s) :
    Through V p e ⁅D,D⁆ (16*s) (four (bracket μ μ)) := by
  have b : Through V p e ⁅D,D⁆ (2*s+2*s) (bracket μ μ) := by
    intro z hz
    obtain ⟨x,hx,hm⟩ := Law.mem_support_bind.mp hz
    obtain ⟨y,hy,rfl⟩ := Law.mem_support_map.mp hm
    obtain ⟨u,hu,i,f⟩ := a x hx
    obtain ⟨v,hv,j,g⟩ := a y hy
    refine ⟨⁅u,v⁆,V.commutator sn sn hu hv,commutator_mem_commutator i j,?_⟩
    rw [map_commutatorElement,map_commutatorElement,f,g]
  have k := b.product b (by positivity) (by positivity)
  exact (k.product k (by positivity) (by positivity)).mono (by linarith)

theorem Through.run (a : Through V p e D s μ) (sn : 0 ≤ s) (n : ℕ) :
    Through V p e D (n*s) (Mixing.run μ n) := by
  induction n with
  | zero =>
    intro x hx
    rw [Mixing.run,Law.support_pure,Finset.mem_singleton] at hx
    exact ⟨1,V.one (by positivity),D.one_mem,by rw [hx,map_one,map_one]⟩
  | succ n ih =>
    rw [Mixing.run,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact a.product ih sn (by positivity)

end BabaiDiameter.Width
