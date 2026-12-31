import BabaiDiameter.LogLog.DepthBits
import BabaiDiameter.LogLog.DepthPrune

/-! Leaf labels and cuts of full commutator trees. A trajectory is
recorded in the original coordinates, before conjugation at the leaves. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open scoped commutatorElement

def leaf {α J : Type} (σ : α → Equiv.Perm J) (g : Equiv.Perm J) (x y : α) :=
  g*(σ x)⁻¹*σ y*g⁻¹

theorem label_tree {G : Type} [Group G] {S : Set G} {n : ℕ} {x : G}
    (h : x ∈ values S n) :
    ∃ f : Bits n → G, (∀ w, f w ∈ S) ∧ tree f = x := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x,fun _ => h,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨u,hu,rfl⟩ := ih ha
    obtain ⟨v,hv,rfl⟩ := ih hb
    let f (w : Bits (n+1)) := if w 0 then v (Fin.tail w) else u (Fin.tail w)
    refine ⟨f,?_,?_⟩
    · intro w
      unfold f
      split
      · exact hv _
      exact hu _
    rw [tree]
    simp only [f,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,ite_false,ite_true]

private theorem tree_cast {G : Type} [Group G] {m n : ℕ} (h : m = n)
    (f : Bits m → G) : tree f = tree (n:=n) (fun w => f (w ∘ Fin.cast h)) := by
  subst n
  rfl

theorem tree_split {G : Type} [Group G] (r i : ℕ) (f : Bits (r+i) → G) :
    tree f = tree (n:=r) (fun w => tree (n:=i) (fun z => f (Fin.append w z))) := by
  induction r with
  | zero =>
    rw [tree.eq_1]
    simp only [Fin.elim0_append]
    exact tree_cast (Nat.zero_add _) f
  | succ r ih =>
    rw [tree_cast (Nat.succ_add r i) f,tree.eq_2,tree.eq_2,ih,ih]
    simp only [Fin.append_cons]

namespace Trajectory
variable {α J β : Type} [DecidableEq J] {σ : α → Equiv.Perm J}
  {E : Finset α} {x y : β → α} {l m : ℕ}
  {u v : (β → α) → (β → α) → Equiv.Perm J}

/-- To preserve the action at a specified input, prescribe at most
§l§ images for each of the two labels at each address. -/
private def Tracks (σ : α → Equiv.Perm J) (E : Finset α) (x y : β → α)
    (u : (β → α) → (β → α) → Equiv.Perm J) (l : ℕ) : Prop :=
  ∀ i : J, ∃ a b : β → List (J × J),
    (∀ w, (a w).length ≤ l ∧ (b w).length ≤ l ∧
      x w ∈ cell σ E (a w) ∧ y w ∈ cell σ E (b w)) ∧
    ∀ x' y' : β → α, (∀ w, x' w ∈ cell σ E (a w)) → (∀ w, y' w ∈ cell σ E (b w)) →
      u x' y' i = u x y i

private theorem append {a b : List (J × J)} {z : α} :
    z ∈ cell σ E (a ++ b) ↔ z ∈ cell σ E a ∧ z ∈ cell σ E b := by
  simp only [mem_cell,List.forall_mem_append]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

private theorem Tracks.mul (hu : Tracks σ E x y u l) (hv : Tracks σ E x y v m) :
    Tracks σ E x y (fun a b => u a b * v a b) (l+m) := by
  intro i
  obtain ⟨c,d,h,eq₁⟩ := hu (v x y i)
  obtain ⟨e,f,k,eq₂⟩ := hv i
  refine ⟨fun w => c w ++ e w,fun w => d w ++ f w,?_,?_⟩
  · intro w
    rw [List.length_append,List.length_append]
    exact ⟨Nat.add_le_add (h w).1 (k w).1,Nat.add_le_add (h w).2.1 (k w).2.1,
      append.mpr ⟨(h w).2.2.1,(k w).2.2.1⟩,append.mpr ⟨(h w).2.2.2,(k w).2.2.2⟩⟩
  intro a b ha hb
  have hc := fun w => append.mp (ha w)
  have hd := fun w => append.mp (hb w)
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,eq₂ a b (fun w => (hc w).2) (fun w => (hd w).2)]
  exact eq₁ a b (fun w => (hc w).1) (fun w => (hd w).1)

private theorem Tracks.inv (hu : Tracks σ E x y u l) :
    Tracks σ E x y (fun a b => (u a b)⁻¹) l := by
  intro i
  obtain ⟨c,d,h,eq⟩ := hu ((u x y).symm i)
  refine ⟨c,d,h,?_⟩
  intro a b ha hb
  apply (u a b).symm_apply_eq.mpr
  exact ((eq a b ha hb).trans ((u x y).apply_symm_apply i)).symm

private theorem Tracks.comm (hu : Tracks σ E x y u l) (hv : Tracks σ E x y v l) :
    Tracks σ E x y (fun a b => ⁅u a b,v a b⁆) (4*l) := by
  simp only [commutatorElement_def,show 4*l = l+l+l+l by omega]
  exact ((hu.mul hv).mul hu.inv).mul hv.inv

private theorem branches {n : ℕ} (f : Bits n → (β → α) → (β → α) → Equiv.Perm J)
    (init : ∀ w, Tracks σ E x y (f w) 1) :
    Tracks σ E x y (fun a b => tree (fun w => f w a b)) (4^n) := by
  induction n with
  | zero => exact init _
  | succ n ih =>
    rw [pow_succ']
    exact (ih (fun w => f (Fin.cons false w)) (fun _ => init _)).comm
      (ih (fun w => f (Fin.cons true w)) (fun _ => init _))

private theorem initial [DecidableEq β] (σ : α → Equiv.Perm J) (g : Equiv.Perm J)
    (hx : ∀ w, x w ∈ E) (hy : ∀ w, y w ∈ E) (z : β) :
    Tracks σ E x y (fun a b => leaf σ g (a z) (b z)) 1 := by
  intro i
  let j := g.symm i
  let t := σ (y z) j
  let k := (σ (x z)).symm t
  let c (w : β) : List (J × J) := if w = z then [(k,t)] else []
  let d (w : β) : List (J × J) := if w = z then [(j,t)] else []
  refine ⟨c,d,?_,?_⟩
  · intro w
    by_cases h : w = z
    · subst w
      have eq : σ (x z) k = t := (σ (x z)).apply_symm_apply t
      simp only [c,d,ite_true,List.length_singleton,le_refl,mem_cell,hx,hy,
        List.forall_mem_singleton,eq,true_and]
      rfl
    simp [c,d,h,mem_cell,hx,hy]
  intro a b ha hb
  have first := (mem_cell.mp (ha z)).2 (k,t) (by simp [c])
  have second := (mem_cell.mp (hb z)).2 (j,t) (by simp [d])
  change g ((σ (a z)).symm (σ (b z) j)) = g k
  exact congrArg g ((congrArg (σ (a z)).symm second).trans
    ((σ (a z)).symm_apply_eq.mpr first.symm))

end Trajectory

theorem trajectory {α J : Type} [DecidableEq J] (σ : α → Equiv.Perm J) (E : Finset α)
    {n : ℕ} (g : Bits n → Equiv.Perm J) (x y : Bits n → α)
    (hx : ∀ w, x w ∈ E) (hy : ∀ w, y w ∈ E)
    (ne : tree (fun w => leaf σ (g w) (x w) (y w)) ≠ 1) :
    ∃ a b : Bits n → List (J × J),
      (∀ w, (a w).length ≤ 4^n ∧ (b w).length ≤ 4^n ∧
        (cell σ E (a w)).Nonempty ∧ (cell σ E (b w)).Nonempty) ∧
      ∀ x' y' : Bits n → α, (∀ w, x' w ∈ cell σ E (a w)) →
        (∀ w, y' w ∈ cell σ E (b w)) →
          tree (fun w => leaf σ (g w) (x' w) (y' w)) ≠ 1 := by
  let f (w : Bits n) (a b : Bits n → α) := leaf σ (g w) (a w) (b w)
  have preserve := Trajectory.branches f (fun w => Trajectory.initial σ (g w) hx hy w)
  have moved : ∃ i : J, tree (fun w => f w x y) i ≠ i := by
    by_contra! all
    exact ne (Equiv.ext all)
  obtain ⟨i,hi⟩ := moved
  obtain ⟨a,b,h,ok⟩ := preserve i
  refine ⟨a,b,fun w => ⟨(h w).1,(h w).2.1,⟨x w,(h w).2.2.1⟩,⟨y w,(h w).2.2.2⟩⟩,?_⟩
  intro x' y' hx' hy' one
  apply hi
  rw [← ok x' y' hx' hy']
  exact congrArg (fun p : Equiv.Perm J => p i) one

end BabaiDiameter.LogLog.Depth
