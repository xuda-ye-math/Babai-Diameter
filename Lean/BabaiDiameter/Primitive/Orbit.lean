import BabaiDiameter.Primitive.Blocks

/-! The order bound for a soluble group acting transitively. -/
set_option autoImplicit false
namespace BabaiDiameter.Primitive
open Subgroup Real Layers
variable {G : Type*} [Group G] {H D : Subgroup G}

variable [Finite G]

theorem split_core (sub : H ≤ D) :
    log (H.normalCore.index) ≤ log D.normalCore.index +
      D.index * log (H.subgroupOf D).normalCore.index := by
  have a := Nat.mul_le_mul_right D.normalCore.index (kernel_index D H)
  rw [Subgroup.relIndex_mul_index (normalCore_mono sub)] at a
  have le := log_le_log (Nat.cast_pos.mpr Subgroup.index_pos) (Nat.cast_le.mpr a)
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr
    Subgroup.index_pos.ne')) (Nat.cast_ne_zero.mpr Subgroup.index_pos.ne'),log_pow,add_comm] at le
  exact le

theorem maximal_bound [Group.IsSolvable G] (h : H ≠ ⊤)
    (maximal : ∀ D : Subgroup G, H < D → D = ⊤) :
    log (H.normalCore.index) ≤ 4*((H.index:ℝ)-1) := by
  obtain ⟨A,n,gen,ab⟩ := descent h maximal
  let B := A.map (QuotientGroup.mk' H.normalCore)
  have inc : log (Nat.card B) ≤ log H.index :=
    log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (regular gen ab))
  have le := log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (records gen))
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr Subgroup.index_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at le
  have pos := (card_log B).trans inc
  have e := quadratic_le_exp_of_nonneg pos
  rw [exp_log (Nat.cast_pos.mpr Subgroup.index_pos)] at e
  rw [index_eq_card H.normalCore]
  linarith only [le,e,pos,automorphisms B,pow_le_pow_left₀ (card_log B) inc 2]

universe u
theorem transitive (n : ℕ) {L : Type u} [Group L] [Finite L] [Group.IsSolvable L]
    (H : Subgroup L) (size : H.index = n) :
    log (H.normalCore.index) ≤ 4*((n:ℝ)-1) := by
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    subst n
    by_cases top : H = ⊤
    · simp [top,normalCore_eq_self]
    by_cases max : ∀ D : Subgroup L, H < D → D = ⊤
    · exact maximal_bound top max
    push Not at max
    obtain ⟨D,lt,nt⟩ := max
    obtain ⟨eq,a,b⟩ := split_index lt nt
    have inside := ih _ a (H.subgroupOf D) rfl
    have outside := ih _ b D rfl
    apply (split_core lt.le).trans
    rw [← eq,Nat.cast_mul]
    linarith only [outside,mul_le_mul_of_nonneg_left inside (Nat.cast_nonneg (α:=ℝ) D.index)]

end BabaiDiameter.Primitive
