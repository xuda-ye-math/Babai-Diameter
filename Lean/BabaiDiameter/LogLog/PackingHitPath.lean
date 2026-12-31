import BabaiDiameter.LogLog.PackingHitSample
import BabaiDiameter.LogLog.PackingHitHeavy

/-! Trajectories of the inverse commutator and recovery from a sampled restriction. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Hit
open scoped Classical

open scoped commutatorElement
variable {G I : Type} [Group G] (p : G →* Equiv.Perm I)

def move (g b : G) := p (g⁻¹*b*g)

def path (q : I) (g : G) (u : G × G) : Triple I :=
  let z := (move p g u.1)⁻¹ q
  let r := (p u.2)⁻¹ z
  (z,r,move p g u.1 r)

def last (q : I) (g : G) (u : G × G) := p u.2 (path p q g u).2.2

def word (t : G × G × G) := ⁅t.1⁻¹*t.2.1*t.1,t.2.2⁆

theorem last_eq (q : I) (g : G) (u : G × G) :
    last p q g u = (p (word (g,u)))⁻¹ q := by
  simp [word,commutatorElement_def,mul_inv_rev,last,path,move,Equiv.Perm.mul_apply]

theorem move_apply (g b : G) (i : I) :
    p g (move p g b i) = p b (p g i) := by
  simp [move,Equiv.Perm.mul_apply]

theorem inv_move_apply (g b : G) (i : I) :
    p g ((move p g b)⁻¹ i) = (p b)⁻¹ (p g i) := by
  simp [move,mul_inv_rev,Equiv.Perm.mul_apply]

theorem recover [DecidableEq I] (q : I) (S : Sets I) (u : G × G) (g h : G)
    (hit : accept S (path p q g u)) (_ : accept S (path p q h u))
    (agree : ∀ a ∈ union S, p g a = p h a)
    (e : last p q g u = last p q h u) : p g q = p h q := by
  let z (x : G) := (move p x u.1)⁻¹ q
  let r (x : G) := (p u.2)⁻¹ (z x)
  let t (x : G) := move p x u.1 (r x)
  have te : t g = t h := (p u.2).injective e
  have tr : p g (t g) = p h (t h) := by
    rw [agree (t g) (Finset.mem_union_right _ (Finset.mem_union_right _ hit.2.2)),te]
  have re : r g = r h := by
    apply (p h).injective
    rw [← agree (r g) (Finset.mem_union_right _ (Finset.mem_union_left _ hit.2.1))]
    apply (p u.1).injective
    rw [← move_apply,← move_apply]
    exact tr
  have ze : z g = z h := ((p u.2)⁻¹).injective re
  apply ((p u.1)⁻¹).injective
  rw [← inv_move_apply,← inv_move_apply]
  change p g (z g) = p h (z h)
  rw [agree (z g) (Finset.mem_union_left _ hit.1),ze]

def InvHot (ν : Law G) (α : ℝ) (i : I) (x : G) :=
  Hot ν (fun y => (p y)⁻¹ i) α x

def light (ν : Law G) (α : ℝ) (q : I) (g : G) (u : G × G) :=
  ¬ InvHot p ν α (p g q) u.1 ∧ ¬ InvHot p ν α ((move p g u.1)⁻¹ q) u.2

end BabaiDiameter.LogLog.Packing.Hit
