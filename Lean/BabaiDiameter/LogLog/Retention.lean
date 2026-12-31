import BabaiDiameter.LogLog.PackingReductionFiber

/-! A single estimate for subsets with small difference group controls
the loss in a passage, without fixing the image subgroup in advance. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Matrix Layers Vtlean.NonVN
open scoped Classical
variable {s : Scales}

variable {f g : Frame s} {T : Finset f.Q} {d : ℝ}

def Retains {G : Type} [Group G] [DecidableEq G] (B : ℝ) (T : Finset G) (d : ℝ) :=
  ∀ E : Finset G, E ⊆ T → E.Nonempty → Small B (closure (Depth.diff E : Set G)) →
    d + log (E.card:ℝ) ≤ log (T.card:ℝ)

namespace Retains

theorem large (h : Retains s.B T d) (dp : 0 < d) (ne : T.Nonempty) :
    ¬ Small s.B (closure (T : Set f.Q)) := by
  intro sm
  have sub : (Depth.diff T:Set f.Q) ⊆ closure (T:Set f.Q) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Depth.mem_diff.mp hz
    exact (Subgroup.closure _).mul_mem ((Subgroup.closure _).inv_mem (subset_closure ha)) (subset_closure hb)
  exact dp.not_ge (le_of_add_le_add_right
    ((h T (Finset.Subset.refl _) ne (sm.subgroup ((closure_le _).mpr sub))).trans_eq
      (zero_add _).symm))

theorem size (h : Retains s.B T d) (unit : 1 ∈ T)
    (p : View.Passage s.B f.view g.view (closure (T:Set f.Q))) (A : Finset g.Q)
    (table : ∀ y, y ∈ A ↔ ∃ u : closure (T:Set f.Q), p.ρ u = y ∧ u.val ∈ T) :
    d ≤ log (A.card:ℝ) := by
  let L := closure (T:Set f.Q)
  let l (z : f.Q) : L := if hz : z ∈ T then ⟨z,subset_closure hz⟩ else 1
  have val (z : f.Q) (hz : z ∈ T) : (l z).val = z := by simp only [l,dite_eq_left hz]
  have mem (z : f.Q) : (l z).val ∈ T := by
    by_cases hz : z ∈ T
    · rwa [val z hz]
    · simp only [l,dite_eq_right hz,OneMemClass.coe_one,unit]

  let q (z : f.Q) : A := ⟨p.ρ (l z),(table _).mpr ⟨l z,rfl,mem z⟩⟩
  obtain ⟨E,sub,ne,num,eq⟩ := PackingReduction.largest T ⟨_,unit⟩ q
  have sm := p.small_ker.map L.subtype
  have inc : (Depth.diff E:Set f.Q) ⊆ p.ρ.ker.map L.subtype := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Depth.mem_diff.mp hz
    refine ⟨(l a)⁻¹*l b,MonoidHom.mem_ker.mpr ?_,?_⟩
    · rw [map_mul,map_inv,inv_mul_eq_one]
      exact congrArg Subtype.val (eq a ha b hb)
    · change (l a).val⁻¹*(l b).val = _
      rw [val a (sub ha),val b (sub hb)]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at num
  have bound := h E sub ne (sm.subgroup ((closure_le _).mpr inc))
  linarith only [num,bound]

theorem descend (h : Retains s.B T d) (dp : 0 < d) (unit : 1 ∈ T)
    (symm : ∀ z ∈ T, z⁻¹ ∈ T) (fit : T ⊆ f.V.sets s.short) :
    ∃ (g : Frame s) (p : View.Passage s.B f.view g.view (closure (T:Set f.Q)))
      (A : Finset g.Q), Admissible A ∧ d ≤ log (A.card:ℝ) ∧
      ∀ y ∈ A, ∃ u : closure (T:Set f.Q), p.ρ u = y ∧ u.val ∈ T := by
  obtain ⟨g,p⟩ := Frame.descend ⟨_,rfl,Finset.coe_subset.mpr fit⟩ (h.large dp ⟨_,unit⟩)
  obtain ⟨A,adm,table⟩ := passage_table T unit symm rfl p
  exact ⟨g,p,A,adm,h.size unit p A table,fun _ hy => (table _).mp hy⟩

end Retains
end BabaiDiameter.LogLog
