import BabaiDiameter.LogLog.PassageWords
import BabaiDiameter.LogLog.WindowWitness

/-! Short conjugators and distinct representatives in a simple quotient.
The lifts retain the radius in the original generating set. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.RootTree
open Vtlean.NonVN Real Subgroup
open scoped Classical commutatorElement

variable {G T : Type} [Group G] [Group T] [Finite T] [IsSimpleGroup T]

private theorem conjugator {D : Finset T} (gen : Subgroup.closure (D:Set T) = ⊤)
    (na : ¬ IsMulCommutative T) {n : ℕ} (np : 0 < n) (size : log (Nat.card T) ≤ n)
    {x y : T} (nx : x ≠ 1) (ny : y ≠ 1) :
    ∃ g ∈ ball D (2*(n:ℝ)), ⁅x,g*y*g⁻¹⁆ ≠ 1 := by
  have limit : log (Nat.card T) < ((2*n:ℕ):ℝ) * log 2 := by
    push_cast
    have p : 0 < (n:ℝ) := Nat.cast_pos.mpr np
    nlinarith only [size,p,mul_lt_mul_of_pos_left log_two_gt_d9 p]
  by_contra! bad
  have all : ∀ a ∈ ({y}:Set T), ∀ g ∈ ball D ((2*n:ℕ):ℝ), Commute x (g*a*g⁻¹) := by
    rintro a ha g hg
    rw [Set.mem_singleton_iff.mp ha]
    push_cast at hg
    exact commutatorElement_eq_one_iff_mul_comm.mp (bad g hg)
  have obs : x ∈ Subgroup.centralizer (Subgroup.normalClosure ({y}:Set T) : Set T) := by
    rw [Subgroup.normalClosure,centralizer_closure,mem_centralizer_iff]
    intro z hz
    obtain ⟨a,ha,h⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨g,rfl⟩ := isConj_iff.mp h
    exact (OrbitTests.full limit all a ha g (by rw [gen]; trivial)).eq.symm
  have top : Subgroup.normalClosure ({y}:Set T) = ⊤ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left
    intro h
    exact ny (Subgroup.mem_bot.mp (h.le (subset_normalClosure (Set.mem_singleton y))))
  have bot := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T)).resolve_right
    (fun h => na (center_eq_top_iff.mp h))
  rw [top,coe_top,centralizer_univ,bot] at obs
  exact nx (mem_bot.mp obs)

theorem support (F : Finset G) (adm : Admissible F) (p : G →* T) (onto : Function.Surjective p)
    (na : ¬ IsMulCommutative T) {n : ℕ} (np : 0 < n) (lo : n ≤ Nat.card T)
    (size : log (Nat.card T) ≤ n) :
    (∃ u : Fin n → G, (∀ i, u i ∈ ball F (n:ℝ)) ∧ Function.Injective (p ∘ u)) ∧
    (∀ x y : G, p x ≠ 1 → p y ≠ 1 →
      ∃ g ∈ ball F (2*(n:ℝ)), p ⁅x,g*y*g⁻¹⁆ ≠ 1) := by
  let D := F.image p
  have gen : Subgroup.closure (D:Set T) = ⊤ := by
    unfold D
    rw [Finset.coe_image,← MonoidHom.map_closure,adm.generates,map_top_of_surjective _ onto]
  let L : Subgroup G := ⊤
  have table (y : T) : y ∈ D ↔ ∃ u : L, (p.comp L.subtype) u = y ∧ u.val ∈ F := by
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨x,trivial⟩,rfl,hx⟩
    rintro ⟨u,rfl,hu⟩
    exact Finset.mem_image.mpr ⟨u.val,hu,rfl⟩
  have lift {r : ℝ} (rp : 0 ≤ r) {y : T} (hy : y ∈ ball D r) :
      ∃ x : G, p x = y ∧ x ∈ ball F r := by
    obtain ⟨x,e,h⟩ := (passage_words F adm.generates _ D table rp y).mp hy
    exact ⟨x.val,e,h⟩
  constructor
  · let _ : Fintype T := Fintype.ofFinite _
    have card : n ≤ (ball D (n:ℝ)).card := by
      by_cases full : ∀ x, x ∈ ball D (n:ℝ)
      · rwa [Finset.eq_univ_of_forall full,Finset.card_univ,← Nat.card_eq_fintype_card]
      exact (growing_ball gen full).le
    obtain ⟨U,sub,num⟩ := Finset.exists_subset_card_eq card
    let e := (Finset.equivFinOfCardEq num).symm
    choose u hu hw using fun i : Fin n => lift (Nat.cast_nonneg _) (sub (e i).property)
    refine ⟨u,hw,?_⟩
    intro i j h
    change p (u i) = p (u j) at h
    rw [hu,hu] at h
    exact e.injective (Subtype.ext h)
  intro x y nx ny
  obtain ⟨a,ha,ne⟩ := conjugator gen na np size nx ny
  obtain ⟨g,rfl,hg⟩ := lift (by positivity) ha
  exact ⟨g,hg,by rwa [map_commutatorElement,map_mul,map_mul,map_inv]⟩

end BabaiDiameter.LogLog.RootTree
