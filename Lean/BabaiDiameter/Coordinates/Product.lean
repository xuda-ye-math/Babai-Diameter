import BabaiDiameter.Coordinates.Isolate

/-! Summing single-coordinate lengths over all factors of a semisimple group. -/
set_option autoImplicit false
namespace BabaiDiameter.Coordinates
open Subgroup Finset
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H P ι : Type*} [Group G] [Group H] [Group P]
  {q : H →* MulAut P} {f : P →* G} {a b : H} {x y : G} {v u : P}
  {V : BallSystem H} {s t r X : ℝ}

variable {T : ι → Type*} [∀ i, Group (T i)] {i j : ι}
  {δ : H →* MulAut (∀ i, T i)} {w : ∀ i, T i}
variable [Finite ι] [∀ i, Finite (T i)]
variable {F : BallSystem (∀ i, T i)} {v₁ v₂ : ∀ i, T i}
  [∀ i, IsSimpleGroup (T i)]

omit [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] in
theorem sum [DecidableEq ι] (sn : 0 ≤ s) (r : ∀ i (x : T i), Pi.mulSingle i x ∈ F.sets s)
    (A : Finset ι) (w : ∀ i, T i) : (fun i => if i ∈ A then w i else 1) ∈ F.sets (A.card*s) := by
  induction A using Finset.induction_on with
  | empty => simpa using! F.one (le_refl (0:ℝ))
  | @insert i A m ih =>
    have e : (fun j => if j ∈ insert i A then w j else 1) =
        Pi.mulSingle i (w i) * fun j => if j ∈ A then w j else 1 := by
      funext j
      by_cases k : j = i
      · subst j; simp [m]
      · simp [k]
    rw [e,card_insert_of_notMem m,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact F.mul sn (by positivity) (r i _) ih

theorem product (na : ∀ i, ¬ IsMulCommutative (T i))
    (size : log (Nat.card (∀ i, T i)) ≤ X) (big : 1 ≤ X) (sn : 0 ≤ s) (st : s ≤ t)
    (gen : Subgroup.closure ((base V δ).sets s : Set (∀ i, T i)) = ⊤)
    (lift : ∀ i, ∀ y, y ∈ (point V δ i).sets t) :
    ∀ y, y ∈ (base V δ).sets (40000*X^7*t) := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  have count := (Expenses.number T).trans (mul_le_mul_of_nonneg_left size (by norm_num))
  have xn := zero_le_one.trans big
  have tn := sn.trans st
  have each (i : ι) : ∀ y : T i, Pi.mulSingle i y ∈ (base V δ).sets (20000*X^6*t) := by
    have a : ∃ w ∈ (base V δ).sets s, w i ≠ 1 := by
      by_contra! bad
      have e : Pi.evalMonoidHom T i = 1 :=
        MonoidHom.eq_of_eqOn_dense gen (fun v m => bad v m)
      obtain ⟨x,h⟩ := exists_ne (1:T i)
      obtain ⟨v,rfl⟩ := onto T i x
      exact h (DFunLike.congr_fun e v)
    obtain ⟨w,m,u⟩ := a
    exact isolate na big sn st gen ((base V δ).mono st m) u (fun j _ => lift j) size
  intro y
  have p := sum (by positivity) each univ y
  simp only [card_univ,mem_univ,ite_true,← Nat.card_eq_fintype_card] at p
  apply (base V δ).mono _ p
  apply (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ 20000*X^6*t)).trans_eq
  ring

end BabaiDiameter.Coordinates
