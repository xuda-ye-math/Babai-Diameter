import BabaiDiameter.LogLog.WidthPass
import BabaiDiameter.LogLog.OrbitTests
import BabaiDiameter.LogLog.Sparse

/-! Transport short words along a passage and remove any occurrences of
the element being conjugated from the conjugating alphabet. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Vtlean.NonVN Real
open scoped Classical

variable {G H : Type} [Group G] [Group H]

private theorem lift_word {K : Type} [Group K] (i : K →* G) (p : K →* H)
    {A : Finset G} {D : Finset H} (letter : ∀ x ∈ A, ∃ u : K, i u = x ∧ p u ∈ D)
    {t : ℝ} (tp : 0 ≤ t) {g : G} (hg : g ∈ ball A t) :
    ∃ u : K, i u = g ∧ p u ∈ ball D t := by
  obtain ⟨w,h,le,rfl⟩ := (mem_ball_iff tp).mp hg
  suffices ∃ u : K, i u = w.prod ∧ p u ∈ ball D w.length by
    obtain ⟨u,e,hu⟩ := this
    exact ⟨u,e,ball_mono le hu⟩
  clear le hg
  induction w with
  | nil => exact ⟨1,map_one i,by rw [map_one]; exact one_ball _ _⟩
  | cons x w ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨u,e,hu⟩ := ih h.2
    have head : ∃ a : K, i a = x ∧ p a ∈ ball D 1 := by
      rcases h.1 with hx|hx
      · obtain ⟨a,rfl,ha⟩ := letter x hx
        exact ⟨a,rfl,subset_ball le_rfl ha⟩
      obtain ⟨a,ha,hd⟩ := letter _ hx
      refine ⟨a⁻¹,by rw [map_inv,ha,inv_inv],?_⟩
      rw [map_inv]
      exact mem_ball_inv (subset_ball le_rfl hd)
    obtain ⟨a,ea,ha⟩ := head
    refine ⟨a*u,by rw [map_mul,ea,e,List.prod_cons],?_⟩
    rw [map_mul,List.length_cons,Nat.cast_succ,add_comm]
    exact mem_ball_mul zero_le_one (Nat.cast_nonneg _) ha hu

theorem passage_words (A : Finset G) {L : Subgroup G}
    (gen : Subgroup.closure (A:Set G) = L) (φ : L →* H) (D : Finset H)
    (table : ∀ y, y ∈ D ↔ ∃ u : L, φ u = y ∧ u.val ∈ A) {t : ℝ} (tp : 0 ≤ t)
    (y : H) : y ∈ ball D t ↔ ∃ u : L, φ u = y ∧ u.val ∈ ball A t := by
  constructor
  · exact lift_word φ L.subtype (fun x hx => (table x).mp hx) tp
  rintro ⟨u,rfl,hu⟩
  have letter (x : G) (hx : x ∈ A) : ∃ v : L, L.subtype v = x ∧ φ v ∈ D := by
    let v : L := ⟨x,gen.le (Subgroup.subset_closure hx)⟩
    exact ⟨v,rfl,(table _).mpr ⟨v,rfl,hx⟩⟩
  obtain ⟨v,e,hv⟩ := lift_word L.subtype φ letter tp hu
  rwa [← show v = u from Subtype.ext e]

/-- Each element kept in the finite set is the product of the original
letters in some prefix. The other letters contribute conjugates of §z§. -/
private theorem prefixes (A : Finset G) (z : G) (w : List G)
    (letters : ∀ x ∈ w, x ∈ insert z (insert z⁻¹ A) ∨ x⁻¹ ∈ insert z (insert z⁻¹ A)) :
    ∃ D : Finset G, D ⊆ ball A w.length ∧ D.card ≤ w.length+1 ∧
      ∃ b ∈ D, ∃ c ∈ Sparse.span z D, w.prod = c*b := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨{1},Finset.singleton_subset_iff.mpr (one_ball _ _),by simp,
      1,Finset.mem_singleton_self _,1,one_mem _,by simp⟩
  | append_singleton w x ih =>
    simp only [List.forall_mem_append,List.forall_mem_singleton] at letters
    obtain ⟨D,sub,num,b,hb,c,hc,eq⟩ := ih letters.1
    rw [List.prod_append,List.prod_singleton,eq,List.length_append,List.length_singleton,
      Nat.cast_add,Nat.cast_one]
    have sub' : D ⊆ ball A ((w.length:ℝ)+1) :=
      sub.trans (ball_mono (le_add_of_nonneg_right zero_le_one))
    have alt : x ∈ ball A 1 ∨ x = z ∨ x = z⁻¹ := by
      have hx := letters.2
      simp only [Finset.mem_insert,inv_eq_iff_eq_inv,inv_inv] at hx
      rcases hx with (h|h|h)|(h|h|h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inl (subset_ball le_rfl h)
      · exact .inr (.inr h)
      · exact .inr (.inl h)
      · exact .inl ((wordBalls A).inv_iff.mp (subset_ball le_rfl h))
    rcases alt with old|new
    · have next := mem_ball_mul (Nat.cast_nonneg _) zero_le_one (sub hb) old
      exact ⟨insert (b*x) D,Finset.insert_subset next sub',
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right num _),
        b*x,Finset.mem_insert_self _ _,c,Sparse.span_mono z (Finset.subset_insert _ _) hc,
        mul_assoc _ _ _⟩
    have move : b*x*b⁻¹ ∈ Sparse.span z D := by
      have h := Sparse.generator z hb
      rcases new with rfl|rfl
      · exact h
      simpa only [mul_inv_rev,inv_inv,mul_assoc] using (Sparse.span z D).inv_mem h
    exact ⟨D,sub',num.trans (Nat.le_succ _),b,hb,c*(b*x*b⁻¹),
      (Sparse.span z D).mul_mem hc move,by group⟩

theorem restrict_conjugators (A : Finset G) (z : G) (F : Finset G)
    {t : ℝ} (tp : 0 ≤ t) (inside : F ⊆ ball (insert z (insert z⁻¹ A)) t) :
    ∃ D : Finset G, 1 ∈ D ∧ D ⊆ ball A t ∧ (D.card:ℝ) ≤ 1+F.card*(t+1) ∧
      ∀ g ∈ F, g*z*g⁻¹ ∈ Subgroup.closure ((fun a => a*z*a⁻¹) '' (D:Set G)) := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨{1},Finset.mem_singleton_self _,Finset.singleton_subset_iff.mpr (one_ball _ _),
      by simp,by simp⟩
  | @insert g F hg ih =>
    obtain ⟨D,unit,sub,num,hit⟩ := ih ((Finset.subset_insert _ _).trans inside)
    obtain ⟨w,h,le,rfl⟩ := (mem_ball_iff tp).mp (inside (Finset.mem_insert_self g F))
    obtain ⟨E,short,size,b,hb,c,hc,eq⟩ := prefixes A z w h
    refine ⟨D ∪ E,Finset.mem_union_left _ unit,
      Finset.union_subset sub (short.trans (ball_mono le)),?_,?_⟩
    · have e : (E.card:ℝ) ≤ (w.length:ℝ)+1 := by exact_mod_cast size
      have count : ((D ∪ E).card:ℝ) ≤ (D.card:ℝ)+E.card :=
        by exact_mod_cast Finset.card_union_le D E
      rw [Finset.card_insert_of_notMem hg,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith only [le,num,e,count]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · apply Sparse.span_mono z Finset.subset_union_right
      rw [eq,show c*b*z*(c*b)⁻¹ = c*(b*z*b⁻¹)*c⁻¹ by group]
      exact (Sparse.span z E).mul_mem ((Sparse.span z E).mul_mem hc (Sparse.generator z hb))
        ((Sparse.span z E).inv_mem hc)
    exact Sparse.span_mono z Finset.subset_union_left (hit x hx)

theorem external_transfer [Finite G] [Finite H] (A : Finset G) (z : G)
    {L : Subgroup G} (gen : Subgroup.closure (↑(insert z (insert z⁻¹ A)):Set G) = L)
    (φ : L →* H) (D : Finset H)
    (table : ∀ y, y ∈ D ↔ ∃ u : L, φ u = y ∧ u.val ∈ insert z (insert z⁻¹ A))
    (u : L) (eq : u.val = z) {t B : ℝ} (tp : 0 ≤ t) (F : Finset H)
    (inside : F ⊆ ball D t)
    (big : ¬Small B (Subgroup.closure ((fun g => g*(φ u)*g⁻¹) '' (F:Set H)))) :
    ∃ E : Finset G, 1 ∈ E ∧ E ⊆ ball A t ∧ (E.card:ℝ) ≤ 1+F.card*(t+1) ∧
      ¬Small B (Subgroup.closure ((fun g => g*z*g⁻¹) '' (E:Set G))) := by
  have lifts (g : H) (hg : g ∈ F) :
      ∃ a : L, φ a = g ∧ a.val ∈ ball (insert z (insert z⁻¹ A)) t :=
    (passage_words _ gen φ D table tp g).mp (inside hg)
  choose! r hit valid using lifts
  let T := F.image (fun g => (r g).val)
  have sub : T ⊆ ball (insert z (insert z⁻¹ A)) t := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hx
    exact valid g hg
  obtain ⟨E,unit,short,num,span⟩ := restrict_conjugators A z T tp sub
  refine ⟨E,unit,short,num.trans ?_,?_⟩
  · have count : (T.card:ℝ) ≤ F.card := Nat.cast_le.mpr Finset.card_image_le
    exact add_le_add_right (mul_le_mul_of_nonneg_right count (by positivity)) _
  intro sm
  have small : Small B ((Sparse.span z E).comap L.subtype) :=
    (small_map L.subtype L.subtype_injective).mp
      (sm.subgroup (Subgroup.map_comap_le _ _))
  apply big
  apply (small.map φ).subgroup
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨g,hg,rfl⟩
  refine ⟨r g*u*(r g)⁻¹,?_,by rw [map_mul,map_mul,map_inv,hit g hg]⟩
  change (r g).val * u.val * (r g).val⁻¹ ∈ Sparse.span z E
  rw [eq]
  exact span _ (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

end BabaiDiameter.LogLog
