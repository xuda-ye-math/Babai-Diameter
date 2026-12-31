import BabaiDiameter.LogLog.Accounts

/-! Avoid all previously used conjugates for each ordered pair of
distinct labels. A single centralizer estimate controls each collision. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open scoped Classical

namespace Supply

variable {G : Type} [Group G] {V : BallSystem G} {k m : ℕ}
  {x : Fin k → G} {y : Fin m → G}

def value (x : Fin k → G) (a b : Fin k) (g : G) := g⁻¹ * (x b)⁻¹ * x a * g

theorem collision {g h : G} {a b : Fin k} (eq : value x a b g = value x a b h) :
    Commute (g*h⁻¹) ((x b)⁻¹*x a) := by
  change g*h⁻¹ * ((x b)⁻¹*x a) = ((x b)⁻¹*x a) * (g*h⁻¹)
  calc
    _ = g * value x a b h * h⁻¹ := by unfold value; group
    _ = g * value x a b g * h⁻¹ := by rw [eq]
    _ = _ := by unfold value; group

def bad (V : BallSystem G) (x : Fin k → G) (y : Fin m → G) (t : Fin k × Fin k × Fin m) :=
  (V.sets (1/10)).filter fun g =>
    t.1 ≠ t.2.1 ∧ value x t.1 t.2.1 g = value x t.1 t.2.1 (y t.2.2)

structure Pool (V : BallSystem G) (x : Fin k → G) : Prop where
  inj : Function.Injective x
  short : ∀ i, x i ∈ V.sets (1/10)
  estimate : ∀ z ∈ V.sets 2, z ≠ 1 →
    (k:ℝ)^3 * (((V.sets 2).filter (fun g => Commute g z)).card:ℝ) < (V.sets (1/10)).card

namespace Pool
variable (d : Pool V x)
include d

theorem bad_bound (hy : ∀ i, y i ∈ V.sets (1/10)) (t : Fin k × Fin k × Fin m) :
    k^3 * (bad V x y t).card ≤ (V.sets (1/10)).card := by
  rcases t with ⟨a,b,j⟩
  by_cases eq : a = b
  · subst b
    simp [bad]
  have hz : (x b)⁻¹*x a ∈ V.sets 2 :=
    V.mono (by norm_num) (V.diff (by norm_num) (by norm_num) (d.short b) (d.short a))
  have ne : (x b)⁻¹*x a ≠ 1 := fun h => eq (d.inj (inv_mul_eq_one.mp h)).symm
  have size : k^3 * ((V.sets 2).filter (fun g => Commute g ((x b)⁻¹*x a))).card <
      (V.sets (1/10)).card := by exact_mod_cast d.estimate _ hz ne
  apply le_trans _ size.le
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn (fun g => g*(y j)⁻¹)
  · intro g hg
    obtain ⟨hg',_,same⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨V.mono (by norm_num)
      (V.mul (by norm_num) (by norm_num) hg' (V.inv (hy j))),collision same⟩
  · exact fun _ _ _ _ h => mul_right_cancel h

theorem fresh (lt : m < k) (hy : ∀ i, y i ∈ V.sets (1/10)) :
    ∃ g ∈ V.sets (1/10), ∀ a b, a ≠ b → ∀ j, value x a b g ≠ value x a b (y j) := by
  let U := Finset.univ.biUnion (bad V x y)
  have small : U.card < (V.sets (1/10)).card := by
    apply Nat.lt_of_mul_lt_mul_left (a:=k^3)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ Finset.card_biUnion_le)
    rw [Finset.mul_sum]
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun t _ => d.bad_bound hy t))
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin]
    apply Nat.mul_lt_mul_of_pos_right _ (Finset.card_pos.mpr ⟨1,V.one (by norm_num)⟩)
    rw [pow_succ',sq]
    have kp := Nat.zero_lt_of_lt lt
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left lt kp) kp
  obtain ⟨g,hg,ng⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  refine ⟨g,hg,?_⟩
  intro a b ab j h
  exact ng (Finset.mem_biUnion.mpr ⟨(a,b,j),Finset.mem_univ _,Finset.mem_filter.mpr ⟨hg,ab,h⟩⟩)

theorem conjugators (m : ℕ) (le : m ≤ k) :
    ∃ y : Fin m → G, (∀ j, y j ∈ V.sets (1/10)) ∧
      ∀ a b, a ≠ b → Function.Injective (fun j => value x a b (y j)) := by
  induction m with
  | zero => exact ⟨Fin.elim0,fun j => Fin.elim0 j,fun _ _ _ j => Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨y,hy,inj⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨g,hg,new⟩ := d.fresh le hy
    refine ⟨Fin.cons g y,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hg
      | succ j => exact hy j
    · intro a b ab
      have e : (fun j => value x a b (Fin.cons (α:=fun _ => G) g y j)) =
          Fin.cons (α:=fun _ => G) (value x a b g) (fun j => value x a b (y j)) := by
        funext j
        cases j using Fin.cases <;> rfl
      rw [e,Fin.cons_injective_iff]
      exact ⟨fun ⟨j,h⟩ => new a b ab j h.symm,inj a b ab⟩

end Pool
end Supply
end BabaiDiameter.LogLog.Quantum
