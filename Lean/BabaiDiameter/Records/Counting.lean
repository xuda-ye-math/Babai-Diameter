import BabaiDiameter.Records.Invariant

/-! Counting generators by a tuple of coordinate records and a short kernel word. -/
set_option autoImplicit false
namespace BabaiDiameter.Records
open Subgroup FactorAction Coordinates
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G α β ι : Type*} [Group G] {V : BallSystem G} {s t r X : ℝ} {S : Finset G}
  {T : ι → Type*} [∀ i, Group (T i)] {i j : ι} {x y : G}
  {q : G →* MulAut (∀ i, T i)} {u : ∀ i, T i} {I M : Set ι}

open scoped Classical

noncomputable def fibre (V : BallSystem G) (q : G →* MulAut (∀ i, T i)) (s : ℝ) :=
  (V.sets (s+s)).filter fun x => x ∈ q.ker

theorem fibre_mem : x ∈ fibre V q s ↔ x ∈ V.sets (s+s) ∧ x ∈ q.ker :=
  Finset.mem_filter

theorem fibre_pos (V : BallSystem G) (q : G →* MulAut (∀ i, T i)) (sn : 0 ≤ s) :
    0 < (fibre V q s).card :=
  Finset.card_pos.mpr ⟨1,fibre_mem.mpr ⟨V.one (add_nonneg sn sn),q.ker.one_mem⟩⟩

theorem count [Finite α] (sn : 0 ≤ s) (sub : S ⊆ V.sets s) (f : S → α)
    (h : ∀ x y, f x = f y → x.val⁻¹*y.val ∈ q.ker) :
    S.card ≤ (fibre V q s).card * Nat.card α := by
  let w := representative f
  have p (x : S) : (w x).val⁻¹*x.val ∈ fibre V q s :=
    fibre_mem.mpr ⟨V.diff sn sn (sub (w x).property) (sub x.property),h _ _ (chosen f x)⟩
  let a := fun x : S => ((⟨_,p x⟩ : fibre V q s),f x)
  have inj : Function.Injective a := by
    intro x y e
    have g : (w x).val⁻¹*x.val = (w y).val⁻¹*y.val := congrArg (fun z => z.1.val)
      (show ((⟨_,p x⟩ : fibre V q s),f x) = (⟨_,p y⟩,f y) from e)
    have l : w x = w y := congr_rep (congrArg Prod.snd e)
    rw [l] at g
    exact Subtype.ext (mul_left_cancel g)
  have le := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=↥S),Fintype.card_coe,
    Nat.card_eq_fintype_card (α:=↥(fibre V q s)),Fintype.card_coe] at le
  exact le

variable [Finite G] [Finite ι] [∀ i, IsSimpleGroup (T i)] [∀ i, Finite (T i)]

theorem cardinal (na : ∀ i, ¬ IsMulCommutative (T i)) (inv : Invariant na q M)
    (sn : 0 ≤ s) (le : s+s ≤ t) (sub : S ⊆ V.sets s)
    (ok : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ I ∪ M, Equal q i x y) → x⁻¹*y ∈ q.ker) :
    S.card ≤ (fibre V q s).card * (Nat.card (Table T M) * Nat.card (∀ i : I, Code V q t i)) := by
  rw [← Nat.card_prod]
  obtain ⟨f,h⟩ := record na inv I sn le sub
  exact count sn sub f (fun x y e => ok _ x.property _ y.property (h x y e))

end BabaiDiameter.Records
