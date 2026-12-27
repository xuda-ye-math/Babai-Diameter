import BabaiDiameter.Coordinates.Fill
import BabaiDiameter.Foundations.Conjugates

/-! Combining two short elements by a commutator without losing the chosen coordinate. -/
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

open Vtlean.NonVN

theorem keep (na : ¬ IsMulCommutative (T i)) (size : log (Nat.card (∀ i, T i)) ≤ X)
    (gen : Subgroup.closure (F.sets s : Set (∀ i, T i)) = ⊤)
    (sn : 0 ≤ s) (a : v₁ i ≠ 1) (b : v₂ i ≠ 1) :
    ∃ g ∈ F.sets (⌈2*X⌉₊*s), ⁅v₁,g*v₂*g⁻¹⁆ i ≠ 1 := by
  classical
  by_contra! h
  let S := conjugates (F.sets s) {v₂} ⌈2*X⌉₊
  have e : Pi.mulSingle i (v₁ i) ∈ Subgroup.centralizer S := by
    apply Subgroup.mem_centralizer_iff_commutator_eq_one'.mpr
    rintro _ ⟨g,t,y,m,rfl⟩
    rw [Set.mem_singleton_iff.mp m]
    have z := h g (F.words sn (Nat.cast_nonneg _) (Finset.Subset.refl _) t)
    funext j
    by_cases r : j = i
    · subst j; simpa [commutatorElement_def] using z
    · simp [commutatorElement_def,Pi.mulSingle_eq_of_ne r]
  have p : Subgroup.closure S = Subgroup.normalClosure {v₂} :=
    short_normal_generation gen _ size
  rw [← centralizer_closure,p] at e
  have l : v₁ i ∈ Subgroup.center (T i) := by
    apply mem_center_iff.mpr
    intro y
    have k := mem_centralizer_iff.mp e _ (Sections.coordinate na
      (show v₂ ∈ normalClosure {v₂} from subset_normalClosure rfl) b y)
    simpa using congrFun k i
  rw [Sections.centerless na] at l
  exact a (Subgroup.mem_bot.mp l)

omit [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] in
theorem kill (w : ∀ i, T i) (eq : v₁ j = 1 ∨ v₂ j = 1) : ⁅v₁,w*v₂*w⁻¹⁆ j = 1 := by
  rcases eq with e | e <;> simp [commutatorElement_def,e]

end BabaiDiameter.Coordinates
