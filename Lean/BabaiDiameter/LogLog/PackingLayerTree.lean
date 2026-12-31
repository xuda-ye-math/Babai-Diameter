import BabaiDiameter.LogLog.OrbitTestsSelect
import BabaiDiameter.LogLog.DepthData

/-! Short centralizer tests and balanced commutators of locally normal subgroups. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing
open Subgroup
open scoped Classical commutatorElement

theorem tests {G : Type} [Group G] [Fintype G] {Ω A C : Finset G} {m : ℕ}
    (short : ShortChains (Ω:Set G) m) (sub : A ⊆ Ω) (dom : C ⊆ Ω) :
    ∃ T : Finset G, T ⊆ A ∧ T.card ≤ m ∧
      ∀ g ∈ C, (∀ a ∈ T, Commute g a) → ∀ a ∈ A, Commute g a := by
  have chain : ShortChains ((C:Set G) ∪ (Ω:Set G)) m := by
    rw [Set.union_eq_self_of_subset_left (Finset.coe_subset.mpr dom)]
    exact short
  obtain ⟨T,card,inside,pass⟩ := OrbitTests.select (Finset.coe_subset.mpr sub) chain
  exact ⟨T,fun _ h => inside _ h,card.le,pass⟩

namespace Ladder
variable {G : Type} [Group G] {H K : Subgroup G} {V : BallSystem G}
  {m t : ℕ} {a u v s r : ℝ} {x y g : G}

def tree (V : BallSystem G) (H : Subgroup G) (t : ℕ) (a : ℝ) : Set G :=
  Depth.values {x | x ∈ H ∧ x ∈ V.sets a} t

def Preserved (V : BallSystem G) (v s : ℝ) (H : Subgroup G) : Prop :=
  ∀ g ∈ V.sets (v/2), ∀ x ∈ V.sets s, x ∈ H → g*x*g⁻¹ ∈ H

theorem step : x ∈ tree V H (t+1) a ↔
    ∃ y ∈ tree V H t a, ∃ z ∈ tree V H t a, ⁅y,z⁆ = x := Iff.rfl

theorem symmetric (hx : x ∈ tree V H t a) : x⁻¹ ∈ tree V H t a := by
  cases t with
  | zero => exact ⟨H.inv_mem hx.1,V.inv hx.2⟩
  | succ t =>
    obtain ⟨y,hy,z,hz,rfl⟩ := step.mp hx
    exact step.mpr ⟨z,hz,y,hy,(commutatorElement_inv y z).symm⟩

theorem mapped (p : G →* G) (le : ∀ x ∈ H, x ∈ V.sets a → p x ∈ K ∧ p x ∈ V.sets u)
    (hx : x ∈ tree V H t a) : p x ∈ tree V K t u := by
  induction t generalizing x with
  | zero => exact le _ hx.1 hx.2
  | succ t ih =>
    obtain ⟨y,hy,z,hz,rfl⟩ := step.mp hx
    exact step.mpr ⟨p y,ih hy,p z,ih hz,(map_commutatorElement p y z).symm⟩

theorem mono (hk : H ≤ K) (le : a ≤ u) : tree V H t a ⊆ tree V K t u :=
  fun _ hx => mapped (MonoidHom.id G) (fun _ h hu => ⟨hk h,V.mono le hu⟩) hx

theorem shift (pre : Preserved V v s H) (vn : 0 ≤ v) (ua : a ≤ s) (an : 0 ≤ a)
    (hg : g ∈ V.sets (v/2)) (hx : x ∈ tree V H t a) :
    g*x*g⁻¹ ∈ tree V H t (a+v) := by
  refine mapped (MulAut.conj g).toMonoidHom ?_ hx
  intro y hy yy
  exact ⟨pre _ hg y (V.mono ua yy) hy,
    V.mono (by linarith only : 2*(v/2)+a ≤ a+v) (V.conjugate (by positivity) an hg yy)⟩

theorem derived (hx : x ∈ tree V H t a) : x ∈ Layers.term H t := by
  induction t generalizing x with
  | zero => exact hx.1
  | succ t ih =>
    obtain ⟨y,hy,z,hz,rfl⟩ := step.mp hx
    exact commutator_mem_commutator (ih hy) (ih hz)

theorem member (hx : x ∈ tree V H t a) : x ∈ H :=
  Layers.le _ _ (derived hx)

theorem radius (an : 0 ≤ a) (hx : x ∈ tree V H t a) : x ∈ V.sets (4^t*a) := by
  induction t generalizing x with
  | zero => rw [pow_zero,one_mul]; exact hx.2
  | succ t ih =>
    obtain ⟨y,hy,z,hz,rfl⟩ := step.mp hx
    have pos : 0 ≤ 4^t*a := by positivity
    exact V.mono (by rw [pow_succ]; exact le_of_eq (by ring))
      (V.commutator pos pos (ih hy) (ih hz))

theorem commute {z : G} (cx : Commute x z) (cy : Commute y z) : Commute ⁅x,y⁆ z := by
  rw [commutatorElement_def]
  exact ((cx.mul_left cy).mul_left cx.inv_left).mul_left cy.inv_left

end Ladder

end BabaiDiameter.LogLog.Packing
