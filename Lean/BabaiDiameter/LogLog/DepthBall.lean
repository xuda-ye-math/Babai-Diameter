import BabaiDiameter.LogLog.DepthBallAction

/-! A matching bit preserves the level and a differing bit decreases
it by `a`. Their commutator propagates the higher level to the root. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Subgroup Real
open scoped commutatorElement

namespace Ball

theorem tree_term {G : Type} [Group G] {H : Subgroup G} {n : ℕ}
    (f : Bits n → G) (mem : ∀ b, f b ∈ H) : tree f ∈ Layers.term H n := by
  induction n with
  | zero => exact mem _
  | succ n ih =>
    exact commutator_mem_commutator
      (ih (fun w => f (Fin.cons false w)) (fun w => mem _))
      (ih (fun w => f (Fin.cons true w)) (fun w => mem _))

theorem propagate {J : Type} {Φ : Subgroup (Equiv.Perm J)} {y : J} {a r h : ℕ}
    (q : Bits r) (f : Bits r → Equiv.Perm J)
    (ok : ∀ b, AtLevel Φ a y (h - a*distance q b) (f b)) :
    AtLevel Φ a y h (tree f) := by
  induction r generalizing h with
  | zero =>
    have same : distance q Fin.elim0 = 0 := by simp [distance]
    simpa only [tree,same,mul_zero,Nat.sub_zero] using ok Fin.elim0
  | succ r ih =>
    obtain ⟨d,w,rfl⟩ : ∃ (d : Bool) (w : Bits r), (Fin.cons d w : Bits (r+1)) = q :=
      ⟨q 0,Fin.tail q,Fin.cons_self_tail q⟩
    have child (c : Bool) :
        AtLevel Φ a y (h - a*(if d = c then 0 else 1))
          (tree (n := r) (fun b => f (Fin.cons c b))) := by
      apply ih w
      intro b
      have e := ok (Fin.cons c b)
      rw [distance_cons,add_comm,mul_add,Nat.sub_add_eq] at e
      exact e
    have left := child false
    have right := child true
    cases d <;> simp only [ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,
      mul_zero,mul_one,Nat.sub_zero] at left right
    · exact (left.branches right).1
    · exact (right.branches left).2

end Ball

theorem one_ball {J : Type} [Finite J] (Φ : Subgroup (Equiv.Perm J))
    {τ a i r t : ℕ} (done : Layers.term Φ τ = ⊥) {P : ℝ} (large : 10 ≤ P)
    (dim : (Nat.card J:ℝ) ≤ P) (ap : 1 ≤ a)
    (it : 3*a+Length.total (10*(1+Real.log P)^2) ≤ i) (cover : τ ≤ a*t)
    (y : J) (q : Bits r) (f : Bits r → Bits i → Equiv.Perm J)
    (mem : ∀ b c, f b c ∈ Φ)
    (fix : ∀ b, distance q b < t → ∀ c, f b c y = y) :
    tree (fun b => tree (f b)) y = y := by
  let B := Φ ⊓ Normalizer.keep {y}
  have fixed (u : Equiv.Perm J) (hu : u ∈ B) : u y = y :=
    (hu.2 y).mpr rfl
  refine Ball.AtLevel.end_point (a := a) ?_ done
  apply Ball.propagate (a := a) q
  intro b
  by_cases close : distance q b < t
  · apply Ball.stabilizer done large dim ap it (show B ≤ Φ from inf_le_left) fixed
    apply Ball.tree_term
    intro c
    refine ⟨mem b c,?_⟩
    intro z
    change f b c z = y ↔ z = y
    exact ⟨fun e => (f b c).injective (e.trans (fix b close c).symm),
      fun e => e.symm ▸ fix b close c⟩
  · have out := cover.trans (Nat.mul_le_mul_left a (le_of_not_gt close))
    rw [Nat.sub_eq_zero_of_le out]
    exact Ball.zero (Layers.le Φ i (Ball.tree_term _ (mem b)))

end BabaiDiameter.LogLog.Depth
