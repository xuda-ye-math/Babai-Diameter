import BabaiDiameter.LogLog.Sparse
import BabaiDiameter.LogLog.OrbitTests

/-! Intersect one large fibre at a time. Each refinement costs at most
the logarithm of the number of possible values for that coordinate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

namespace OneNear

variable {G : Type} {A D F : Finset G}

theorem fibre (ne : D.Nonempty) (sub : D ⊆ A) (p : G → G) :
    ∃ E : Finset G, E.Nonempty ∧ E ⊆ D ∧
      log D.card ≤ log E.card + log (A.image p).card ∧ ∀ a ∈ E, ∀ b ∈ E, p a = p b := by
  let Y := A.image p
  let C (u : G) := D.filter (fun a => p a = u)
  have hit : Set.MapsTo p (D:Set G) (Y:Set G) := fun _ ha => Finset.mem_image_of_mem _ (sub ha)
  have yn : Y.Nonempty := (ne.mono sub).image p
  obtain ⟨y,_,best⟩ := Finset.exists_max_image Y (fun u => (C u).card) yn
  have num : D.card ≤ Y.card * (C y).card := by
    rw [Finset.card_eq_sum_card_fiberwise hit,← smul_eq_mul]
    exact Finset.sum_le_card_nsmul Y _ _ best
  have dp : 0 < D.card := Finset.card_pos.mpr ne
  have cp : 0 < (C y).card := Nat.pos_of_ne_zero (fun z => by
    rw [z,mul_zero] at num
    exact dp.not_ge num)
  refine ⟨C y,Finset.card_pos.mp cp,Finset.filter_subset _ _,?_,?_⟩
  · have le := log_le_log (Nat.cast_pos.mpr dp) (Nat.cast_le (α:=ℝ) |>.mpr num)
    rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr (Finset.card_pos.mpr yn)).ne'
      (Nat.cast_pos.mpr cp).ne',add_comm] at le
    exact le
  intro a ha b hb
  exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm

theorem records (ne : A.Nonempty) (p : G → G → G) {δ : ℝ}
    (size : ∀ i ∈ F, log (A.image (p i)).card ≤ δ) :
    ∃ D : Finset G, D.Nonempty ∧ D ⊆ A ∧ log A.card ≤ log D.card + F.card*δ ∧
      ∀ a ∈ D, ∀ b ∈ D, ∀ i ∈ F, p i a = p i b := by
  induction F using Finset.induction_on with
  | empty => exact ⟨A,ne,Finset.Subset.refl _,by simp,by simp⟩
  | @insert i F fresh ih =>
    obtain ⟨D,nd,sub,le,eq⟩ := ih (fun j hj => size j (Finset.mem_insert_of_mem hj))
    obtain ⟨E,n,inc,bound,same⟩ := fibre nd sub (p i)
    refine ⟨E,n,inc.trans sub,?_,?_⟩
    · rw [Finset.card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
      linarith only [le,bound,size i (Finset.mem_insert_self i F)]
    intro a ha b hb j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact same a ha b hb
    exact eq a (inc ha) b (inc hb) j h

theorem split (ne : A.Nonempty) (p : G → G → G) {m : ℕ}
    (mp : 1 ≤ m) (num : F.card < m) :
    (∃ i ∈ F, log (A.card:ℝ)/(2*m:ℝ) ≤ log (A.image (p i)).card) ∨
    ∃ D : Finset G, D.Nonempty ∧ D ⊆ A ∧ log (A.card:ℝ)/(2*m:ℝ) ≤ log D.card ∧
      ∀ a ∈ D, ∀ b ∈ D, ∀ i ∈ F, p i a = p i b := by
  by_cases h : ∃ i ∈ F, log (A.card:ℝ)/(2*m:ℝ) ≤ log (A.image (p i)).card
  · exact .inl h
  push Not at h
  obtain ⟨D,n,sub,le,eq⟩ := records ne p (fun i hi => (h i hi).le)
  refine .inr ⟨D,n,sub,?_,eq⟩
  have pos : 0 < (m:ℝ) := Nat.cast_pos.mpr mp
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (show F.card + 1 ≤ m from num)
  rw [Nat.cast_succ] at hi
  let d := log (A.card:ℝ)/(2*m:ℝ)
  have nn : 0 ≤ d := div_nonneg (log_nonneg
    (Nat.one_le_cast.mpr (Finset.card_pos.mpr ne))) (by positivity)
  have paid : 2*m*d = log A.card := mul_div_cancel₀ _ (by positivity)
  change d ≤ log D.card
  change log A.card ≤ log D.card + F.card*d at le
  linarith only [le,paid,mul_le_mul_of_nonneg_right hi nn,mul_nonneg pos.le nn]

end OneNear
end BabaiDiameter.LogLog
