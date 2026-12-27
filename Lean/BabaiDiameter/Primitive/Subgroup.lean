import BabaiDiameter.Primitive.Order
import BabaiDiameter.Layers.Central

/-! Soluble groups have a short derived term inside every subgroup of bounded index. -/
set_option autoImplicit false
namespace BabaiDiameter.Primitive
open Real Subgroup Layers Length
open scoped commutatorElement
variable {G : Type*} [Group G] {H D : Subgroup G}

theorem combine {i j : ℕ} (a : Subgroup.derivedSeries G i ≤ D)
    (b : Subgroup.derivedSeries D j ≤ H.subgroupOf D) :
    Subgroup.derivedSeries G (i+j) ≤ H := by
  rw [← Layers.top,Layers.add,Layers.top]
  refine (Layers.mono a j).trans ?_
  rw [← inside]
  exact Subgroup.map_le_iff_le_comap.mpr b

theorem split_index [Finite G] (lt : H < D) (nt : D ≠ ⊤) :
    (H.subgroupOf D).index * D.index = H.index ∧
    (H.subgroupOf D).index < H.index ∧ D.index < H.index := by
  have eq := relIndex_mul_index lt.le
  have k := two_index nt
  have nz : H.relIndex D ≠ 1 := mt relIndex_eq_one.mp lt.not_ge
  have p : 0 < H.relIndex D := Subgroup.index_pos (H:=H.subgroupOf D)
  have l : 1 < H.relIndex D := by omega
  refine ⟨eq,?_,?_⟩
  · rw [← eq]
    exact lt_mul_of_one_lt_right p k
  · rw [← eq]
    exact lt_mul_of_one_lt_left Subgroup.index_pos l

universe u
theorem subgroup {x : ℝ} (p : Prior x) {n : ℕ} (fit : (n:ℝ) ≤ 1+2*x)
    {L : Type u} [Group L] [Finite L] [Group.IsSolvable L] (H : Subgroup L)
    (le : H.index ≤ n) : Subgroup.derivedSeries L (Length.allowance n) ≤ H := by
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    by_cases top : H = ⊤
    · rw [top]; exact le_top
    have h := (Nat.cast_le.mpr le).trans fit
    apply le_trans (Subgroup.derivedSeries_antitone L (Length.mono Subgroup.index_pos le))
    by_cases max : ∀ D : Subgroup L, H < D → D = ⊤
    · exact maximal p top h max
    push Not at max
    obtain ⟨D,lt,nt⟩ := max
    obtain ⟨eq,a,b⟩ := split_index lt nt
    have j := ih _ (a.trans_le le) ((Nat.cast_le.mpr a.le).trans h) (H.subgroupOf D) le_rfl
    have i := ih _ (b.trans_le le) ((Nat.cast_le.mpr b.le).trans h) D le_rfl
    have r := Length.product (Subgroup.index_pos (H:=H.subgroupOf D)) (Subgroup.index_pos (H:=D))
    rw [eq,add_comm] at r
    exact (Subgroup.derivedSeries_antitone L r).trans (combine i j)


end BabaiDiameter.Primitive
