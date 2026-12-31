import BabaiDiameter.Blocks.Measured
import BabaiDiameter.Lifts.Quotient

/-! Replace each block by the points in the corresponding fibre.
The permutation lifts by matching points with the same position
in a fixed enumeration of each fibre. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Exclude
open Blocks Subgroup
variable {I J G : Type} [Fintype I] [DecidableEq J] {e : I → J}
  {L : Subgroup (Equiv.Perm J)}

theorem expand (onto : Function.Surjective e)
    (pres : ∀ x ∈ L, ∀ j, dim e (x j) = dim e j) :
    ∃ p : L →* Equiv.Perm I, Function.Injective p ∧ ∀ (x : L) (i : I),
      e (p x i) = x.val (e i) := by
  let a (j : J) := Fintype.equivFin (Fiber e j)
  let r (i : I) := (a (e i) ⟨i,rfl⟩).val
  have rank (i : I) {j : J} (h : e i = j) : r i = (a j ⟨i,h⟩).val := by subst j; rfl
  have uniq (i k : I) (h : e i = e k) (t : r i = r k) : i = k := by
    rw [rank i h] at t
    exact congrArg Subtype.val ((a _).injective (Fin.ext t))
  have exists_image (x : L) (i : I) : ∃ k : I, e k = x.val (e i) ∧ r k = r i := by
    have lt : r i < dim e (x.val (e i)) := by
      rw [pres x.val x.property]
      exact (a (e i) ⟨i,rfl⟩).isLt
    let k := (a _).symm ⟨r i,lt⟩
    refine ⟨k.val,k.property,?_⟩
    rw [rank k.val k.property]
    exact congrArg Fin.val ((a _).apply_symm_apply _)
  choose f label pos using exists_image
  have one (i : I) : f 1 i = i := uniq _ _ (label 1 i) (pos _ _)
  have mul (x y : L) (i : I) : f (x*y) i = f x (f y i) := by
    apply uniq
    · rw [label,label,label]
      rfl
    · rw [pos,pos,pos]
  let p : L →* Equiv.Perm I :=
    { toFun x :=
        { toFun := f x
          invFun := f x⁻¹
          left_inv := fun i => by rw [← mul,inv_mul_cancel,one]
          right_inv := fun i => by rw [← mul,mul_inv_cancel,one] }
      map_one' := Equiv.Perm.ext one
      map_mul' x y := Equiv.Perm.ext (mul x y) }
  refine ⟨p,?_,label⟩
  intro x y h
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro j
  obtain ⟨i,rfl⟩ := onto j
  exact (label x i).symm.trans ((congrArg e (Equiv.congr_fun h i)).trans (label y i))

omit [DecidableEq J] in
theorem moved_points {p : L →* Equiv.Perm I}
    (label : ∀ (x : L) (i : I), e (p x i) = x.val (e i)) (x : L) :
    Blocks.weight e (fun j => x.val j ≠ j) ≤ (Nat.card {i : I // p x i ≠ i}:ℝ) := by
  classical
  rw [Blocks.weight,@Finset.sum_boole I ℝ _ (fun i => x.val (e i) ≠ e i)
    (fun _ => Classical.propDecidable _) Finset.univ,Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  exact @Finset.monotone_filter_right I _ _ _ (fun _ => Classical.propDecidable _) _
    fun i _ h t => h ((label x i).symm.trans (congrArg e t))

variable [DecidableEq I] [Group G] {V : BallSystem G} {r Y : ℝ}
  {M : G → Matrix I I ℂ} {D : Subgroup G} {π : G → Equiv.Perm J}

theorem dimensions (a : Blocks.Action V r Y D M e π) {S : Finset G}
    (sub : S ⊆ V.sets r) : ∀ x ∈ (Lifts.second S π).range, ∀ j, dim e (x j) = dim e j := by
  rw [Lifts.image]
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g,hg,rfl⟩ := hx
    have h : Within V r Y 0 g := by simpa [Within] using sub hg
    exact a.dimensions (a.toChart.mono h (by decide))
  | one => exact fun _ => rfl
  | mul x y _ _ u v => exact fun j => (u (y j)).trans (v j)
  | inv x _ u =>
    exact fun j => (u (x⁻¹ j)).symm.trans (congrArg (dim e) (x.apply_symm_apply j))

end BabaiDiameter.LogLog.Exclude
