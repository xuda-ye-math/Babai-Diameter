import BabaiDiameter.Expenses.Soluble
import BabaiDiameter.Sharing.Product

/-! One nonidentity element in each factor supplies a large soluble subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Expenses
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}
open Finset Packing
variable {t U R D : ℝ}

variable {P : Type*} [Group P] {q : G →* P} [Group.IsSolvable q.ker]
  [Finite ι] [∀ i, Finite (T i)] [∀ i, Nontrivial (T i)]

theorem number (T : ι → Type*) [∀ i, Group (T i)] [∀ i, Finite (T i)] [∀ i, Nontrivial (T i)] :
    (Nat.card ι:ℝ) ≤ 2 * log (Nat.card (∀ i, T i)) := by
  have i := Sharing.count (Set.univ : Set ι) T
  rw [Set.ncard_univ] at i
  have le : Nat.card (∀ i : (Set.univ : Set ι), T i) ≤ Nat.card (∀ i, T i) :=
    Nat.card_le_card_of_surjective _ Sections.project_onto
  exact i.trans (mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr le)) (by norm_num))

theorem cyclic {a : (∀ i, T i) →* P} (inj : Function.Injective a)
    (l : Lifts.Lift F s q) (pay : SolubleBound F s U) : (Nat.card ι:ℝ) ≤ 2*U := by
  choose x ne using fun i => exists_ne (1:T i)
  let B := fun i => Subgroup.zpowers (x i)
  have : ∀ i, Nontrivial (B i) := fun i =>
    (Subgroup.nontrivial_iff_ne_bot _).mpr (mt Subgroup.zpowers_eq_bot.mp (ne i))
  let h : (∀ i, B i) →* (∀ i, T i) :=
    MonoidHom.pi fun i => (B i).subtype.comp (Pi.evalMonoidHom (fun j => ↥(B j)) i)
  have hi : Function.Injective h :=
    fun _ _ eq => funext fun i => Subtype.ext (congrFun eq i)
  have solv : Group.IsSolvable (∀ i, B i) := Group.isSolvable_of_comm fun u v =>
    funext fun i => isMulCommutative_iff.mp (Subgroup.zpowers_isMulCommutative (x i)) (u i) (v i)
  exact (number (fun i => ↥(B i))).trans (mul_le_mul_of_nonneg_left
    (subgroup_cost (a:=a.comp h) (inj.comp hi) l pay) (by norm_num))

end BabaiDiameter.Expenses
