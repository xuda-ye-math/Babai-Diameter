import BabaiDiameter.LogLog.SparseRadical

/-! Each enlargement keeps the old list of binary products fixed.
Only letters in the new commutator witnesses need to be added. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

namespace Sparse
variable {s : Scales} {G : Type} [Group G]
  {V : BallSystem G} {A : Finset G} {m : ℕ}

namespace Setup
variable {z w x : G} {F : Finset G}

variable (h : Setup s V A m)
include h

theorem short_letter (sz : z ∈ V.sets ((s.P:ℝ)^10)) {g : G} (hg : g ∈ ball A (s.W^5/10)) :
    g*z*g⁻¹ ∈ V.sets ((s.P:ℝ)^11) := by
  have wp := s.Wp
  exact V.mono (letters s) (V.conjugate (by positivity) (by positivity)
    (V.words (by positivity) (by positivity) h.gen.short hg) sz)

theorem controlled (sz : z ∈ V.sets ((s.P:ℝ)^10)) (sub : F ⊆ ball A (s.W^5/10)) :
    Controlled V ((s.P:ℝ)^11) (span z F) := by
  refine ⟨_,rfl,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact h.short_letter sz (sub hg)

variable [Finite G]

theorem expand (sz : z ∈ V.sets ((s.P:ℝ)^10)) {i : ℕ} (hi : i+1 ≤ depth s)
    (hx : x ∈ stage A {z} (length s i)) (nx : x ≠ 1) (sx : x ∈ V.sets (cost s 12 i)) :
    ∃ U : Finset G, U ⊆ ball A (s.W^5/10) ∧ U.card ≤ m ∧
      ∃ g ∈ span z U, ⁅x,g*x*g⁻¹⁆ ≠ 1 ∧ g ∈ V.sets ((s.P:ℝ)^12) ∧
        ⁅x,g*x*g⁻¹⁆ ∈ stage A {z} (length s (i+1)) := by
  let F := ball A (length s (i+1):ℝ)
  let L := stage A {z} (length s (i+1))
  have sub : F ⊆ ball A (s.W^5/10) := ball_mono (length_fit s hi)
  have short : alphabet z F ⊆ V.sets ((s.P:ℝ)^11) := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hy
    exact h.short_letter sz (sub hg)
  have eq : span z F = L := span_ball _ _ _
  have xL : x ∈ L := stage_mono (by rw [length_succ]; omega) hx
  have size := V.mono (cost_fit s (Nat.le_of_succ_le hi) (by decide : 12+2 ≤ 15)) sx
  have bad : ¬ ∀ g ∈ Subgroup.closure (alphabet z F : Set G), Commute x (g*x*g⁻¹) := by
    rw [alphabet_span,eq]
    intro commute
    obtain ⟨B,sol,norm,mem⟩ := commute_subgroup L xL commute
    apply nx (h.radical norm mem size ?_)
    intro g hg
    unfold L
    rw [length_succ]
    apply stage_conjugate hx
    rwa [Nat.cast_mul,Nat.cast_ofNat]
  obtain ⟨g,hg,sg,b⟩ := h.test short (V.mono (pow_le_pow_right₀ s.P1 (by decide)) size) bad
  obtain ⟨U,inc,num,gu⟩ := used hg
  have gl : g ∈ L := eq.le (span_mono z inc gu)
  refine ⟨U,inc.trans sub,num,g,gu,b,sg,?_⟩
  exact L.commutator_le_self (commutator_mem_commutator xL
    (L.mul_mem (L.mul_mem gl xL) (L.inv_mem gl)))

theorem run (sz : z ∈ V.sets ((s.P:ℝ)^10)) (hw : w ∈ stage A {z} (radius s)) (nw : w ≠ 1)
    (sw : w ∈ V.sets ((s.P:ℝ)^12)) (i : ℕ) (hi : i ≤ depth s) :
    ∃ F : Finset G, F ⊆ ball A (s.W^5/10) ∧ F.card ≤ i*m ∧
      ∃ x ∈ stage A {z} (length s i), x ≠ 1 ∧ x ∈ V.sets (cost s 12 i) ∧
        ∀ R : Subgroup G, w ∈ R → span z F ≤ Subgroup.normalizer (R:Set G) → x ∈ term R i := by
  induction i with
  | zero =>
    refine ⟨∅,Finset.empty_subset _,by simp,w,by simpa [length] using hw,nw,
      by simpa [cost] using sw,fun _ mem _ => mem⟩
  | succ i ih =>
    obtain ⟨F,sub,num,x,hx,nx,sx,deep⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨U,inc,c,g,gu,n,sg,b⟩ := h.expand sz hi hx nx sx
    refine ⟨F ∪ U,Finset.union_subset sub inc,?_,_,b,n,next_cost le_rfl sx sg,?_⟩
    · rw [Nat.succ_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add num c)
    intro R mem norm
    have xi := deep R mem ((span_mono z Finset.subset_union_left).trans norm)
    have ng := norm (span_mono z Finset.subset_union_right gu)
    exact commutator_mem_commutator xi ((mem_normalizer_iff.mp (normal_term ng i) x).mp xi)

theorem escape (sz : z ∈ V.sets ((s.P:ℝ)^10)) (hw : w ∈ stage A {z} (radius s)) (nw : w ≠ 1)
    (sw : w ∈ V.sets ((s.P:ℝ)^12)) :
    ∃ F : Finset G, F ⊆ ball A (s.W^5/10) ∧ F.card ≤ depth s*m ∧
      ∀ J : Subgroup G, span z F ≤ J → ∀ R : Subgroup J, R.Normal → Group.IsSolvable R →
        w ∉ R.map J.subtype := by
  obtain ⟨F,sub,num,x,_,nx,_,deep⟩ := h.run sz hw nw sw _ le_rfl
  refine ⟨F,sub,num,?_⟩
  intro J le R n sol mem
  have t := deep _ mem (le.trans (normal_image R))
  have : Group.IsSolvable (R.map J.subtype) :=
    Group.isSolvable_of_surjective (J.subtype.subgroupMap_surjective R)
  rw [depth,Length.end_subgroup h.gen.size] at t
  exact nx (Subgroup.mem_bot.mp t)

end Setup

end Sparse
end BabaiDiameter.LogLog
