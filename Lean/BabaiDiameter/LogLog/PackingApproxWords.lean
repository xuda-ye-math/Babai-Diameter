import BabaiDiameter.LogLog.PackingPerm

/-! Pair each generator with its approximate permutation. Left translation
preserves Hamming distance, so either sign of a letter costs one defect. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical
namespace Approximation
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]

def distance (σ τ : Equiv.Perm I) : ℝ :=
  ((univ.filter fun i => σ i ≠ τ i).card:ℝ)

theorem left (a b c : Equiv.Perm I) : distance (a*b) (a*c) = distance b c := by
  simp only [distance,Equiv.Perm.mul_apply,ne_eq,a.injective.eq_iff]

theorem symm (a b : Equiv.Perm I) : distance a b = distance b a := by
  unfold distance
  exact congrArg (fun S : Finset I => (S.card:ℝ)) (filter_congr fun _ _ => ne_comm)

theorem triangle (a b c : Equiv.Perm I) : distance a c ≤ distance a b + distance b c := by
  have sub : (univ.filter fun i => a i ≠ c i) ⊆
      (univ.filter fun i => a i ≠ b i) ∪ (univ.filter fun i => b i ≠ c i) := by
    intro i hi
    apply mem_union.mpr
    by_cases e : a i = b i
    · exact .inr (mem_filter.mpr ⟨mem_univ _,fun t => (mem_filter.mp hi).2 (e.trans t)⟩)
    exact .inl (mem_filter.mpr ⟨mem_univ _,e⟩)
  unfold distance
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))

variable (V : BallSystem G) (p : G → Equiv.Perm I) {M : ℝ}
  (mul : ∀ g ∈ V.sets (2*M), ∀ h ∈ V.sets (2*M), h*g ∈ V.sets (2*M) →
      ((univ.filter fun i => p (h*g) i ≠ p h (p g i)).card:ℝ) ≤ (Fintype.card I:ℝ)/M)

def paired := (V.sets 2).image fun g => (g,p g)

theorem letters {a : G × Equiv.Perm I} (h : a ∈ paired V p ∨ a⁻¹ ∈ paired V p) :
    a.1 ∈ V.sets 2 ∧ (a.2 = p a.1 ∨ a.2⁻¹ = p a.1⁻¹) := by
  rcases h with h|h
  · obtain ⟨g,hg,e⟩ := mem_image.mp h
    rw [← e]
    exact ⟨hg,.inl rfl⟩
  · obtain ⟨g,hg,e⟩ := mem_image.mp h
    have eq : a = (g,p g)⁻¹ := by rw [e,inv_inv]
    rw [eq]
    exact ⟨V.inv hg,.inr (by simp)⟩

include mul

theorem unit (mp : 0 ≤ M) : distance (p 1) 1 ≤ (Fintype.card I:ℝ)/M := by
  have a := V.one (by positivity : (0:ℝ) ≤ 2*M)
  have le : distance (p (1*1)) (p 1*p 1) ≤ (Fintype.card I:ℝ)/M :=
    mul 1 a 1 a (by rw [one_mul]; exact a)
  rw [one_mul] at le
  exact (show distance (p 1) 1 = distance (p 1) (p 1*p 1) by
    rw [← left (p 1) (p 1) 1,mul_one,symm]).le.trans le

theorem step {a : G × Equiv.Perm I} (h : a ∈ paired V p ∨ a⁻¹ ∈ paired V p)
    (mp : 1 ≤ M) (b : G × Equiv.Perm I)
    (hb : b.1 ∈ V.sets (2*M)) (hab : a.1*b.1 ∈ V.sets (2*M)) :
    distance (p (a.1*b.1)) (a.2*b.2) ≤ (Fintype.card I:ℝ)/M + distance (p b.1) b.2 := by
  obtain ⟨ha,eq⟩ := letters V p h
  have len := V.mono (by linarith only [mp] : 2 ≤ 2*M) ha
  rcases eq with eq|eq
  · rw [eq]
    apply (triangle _ (p a.1*p b.1) _).trans
    rw [left]
    exact add_le_add (mul b.1 hb a.1 len hab) le_rfl
  · rw [← left a.2⁻¹,inv_mul_cancel_left,eq]
    apply (triangle _ (p b.1) _).trans
    apply add_le_add _ le_rfl
    rw [symm]
    have le : distance (p (a.1⁻¹*(a.1*b.1))) (p a.1⁻¹*p (a.1*b.1)) ≤
        (Fintype.card I:ℝ)/M :=
      mul _ hab _ (V.inv len) (by rw [inv_mul_cancel_left]; exact hb)
    rwa [inv_mul_cancel_left] at le

theorem words (mp : 1 ≤ M) (w : List (G × Equiv.Perm I))
    (letters' : ∀ a ∈ w, a ∈ paired V p ∨ a⁻¹ ∈ paired V p) (len : (w.length:ℝ) ≤ M) :
    w.prod.1 ∈ V.sets (2*(w.length:ℝ)) ∧
      distance (p w.prod.1) w.prod.2 ≤ ((w.length:ℝ)+1)*((Fintype.card I:ℝ)/M) := by
  induction w with
  | nil =>
    simp only [List.length_nil,List.prod_nil,Nat.cast_zero,mul_zero,zero_add,one_mul]
    exact ⟨V.one le_rfl,unit V p mul (zero_le_one.trans mp)⟩
  | cons a w ih =>
    rw [List.length_cons,Nat.cast_succ] at len
    rw [List.forall_mem_cons] at letters'
    obtain ⟨inside,prev⟩ := ih letters'.2 (by linarith only [len])
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,Prod.fst_mul,Prod.snd_mul]
    have full : a.1*w.prod.1 ∈ V.sets (2*((w.length:ℝ)+1)) :=
      V.mono (le_of_eq (by ring : (2:ℝ)+2*w.length = 2*(w.length+1)))
        (V.mul (by norm_num) (by positivity) (letters V p letters'.1).1 inside)
    refine ⟨full,?_⟩
    have e := step V p mul letters'.1 mp w.prod
      (V.mono (by linarith only [len]) inside) (V.mono (by linarith only [len]) full)
    exact (e.trans (add_le_add le_rfl prev)).trans_eq (by ring)

end Approximation
end BabaiDiameter.LogLog.Packing
