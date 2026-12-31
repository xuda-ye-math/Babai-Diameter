import BabaiDiameter.LogLog.PackingPhaseNear

/-! Maximal separation of row products. Nearby selected rows determine every row. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.PhaseRows
open Matrix Real Finset HS
open scoped Classical commutatorElement ComplexOrder

variable {G A B : Type} {Y : Finset G} {p : G → A → B → ℂ} {δ k : ℝ} {R : Finset A}

def prodRow (p : G → A → B → ℂ) (R : Finset A) (y : G) (b : B) :=
  ∏ i ∈ R, p y i b

def Separated (Y : Finset G) (p : G → A → B → ℂ) (δ : ℝ) (R : Finset A) : Prop :=
  ∀ F ⊆ R, ∀ T ⊆ R, F ≠ T →
    ∃ y ∈ Y, ∃ b, δ ≤ ‖prodRow p F y b - prodRow p T y b‖

theorem maximal [Fintype A] (Y : Finset G) (p : G → A → B → ℂ) (δ : ℝ) :
    ∃ R, Separated Y p δ R ∧ ∀ i ∉ R, ¬Separated Y p δ (insert i R) := by
  have empty : Separated Y p δ ∅ := by
    intro F hF T hT ne
    exact False.elim (ne ((subset_empty.mp hF).trans (subset_empty.mp hT).symm))
  obtain ⟨R,hr,best⟩ := (univ.filter (Separated Y p δ)).exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  exact ⟨R,(mem_filter.mp hr).2,fun i hi h => (card_lt_card (ssubset_insert hi)).not_ge
    (best _ (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

private theorem dependence (unit : ∀ y i j, ‖p y i j‖ = 1)
    (sep : Separated Y p δ R) {i : A} (fail : ¬Separated Y p δ (insert i R)) :
    ∃ F ⊆ R, ∃ T ⊆ R, ∀ y ∈ Y, ∀ j, ‖p y i j*prodRow p F y j-prodRow p T y j‖ < δ := by
  unfold Separated at fail
  push Not at fail
  obtain ⟨F,hF,T,hT,ne,small⟩ := fail
  by_cases hf : i ∈ F
  · by_cases ht : i ∈ T
    · have n : F.erase i ≠ T.erase i := fun e => ne (by
        rw [← insert_erase hf,e,insert_erase ht])
      obtain ⟨y,hy,j,large⟩ := sep _ (subset_insert_iff.mp hF) _ (subset_insert_iff.mp hT) n
      have m := small y hy j
      unfold prodRow at m
      rw [← mul_prod_erase _ _ hf,← mul_prod_erase _ _ ht,
        ← mul_sub,norm_mul,unit,one_mul] at m
      exact False.elim (large.not_gt m)
    · refine ⟨_,subset_insert_iff.mp hF,_,(subset_insert_iff_of_notMem ht).mp hT,?_⟩
      intro y hy j
      simpa only [prodRow,mul_prod_erase F (fun a => p y a j) hf] using small y hy j
  · by_cases ht : i ∈ T
    · refine ⟨_,subset_insert_iff.mp hT,_,(subset_insert_iff_of_notMem hf).mp hF,?_⟩
      intro y hy j
      rw [norm_sub_rev]
      simpa only [prodRow,mul_prod_erase T (fun a => p y a j) ht] using small y hy j
    · obtain ⟨y,hy,j,h⟩ := sep _ ((subset_insert_iff_of_notMem hf).mp hF)
        _ ((subset_insert_iff_of_notMem ht).mp hT) ne
      exact False.elim (h.not_gt (small y hy j))

private theorem prod_near {f g : A → ℂ} (u : ∀ i, ‖f i‖ = 1) (v : ∀ i, ‖g i‖ = 1)
    (sub : ∀ i ∈ R, ‖f i - g i‖ ≤ δ) :
    ‖(∏ i ∈ R, f i) - ∏ i ∈ R, g i‖ ≤ R.card*δ := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ a ∈ F, g a) _).trans
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul,u,one_mul,norm_prod]
    simp only [v,prod_const_one,mul_one]
    exact add_le_add (ih (fun a ha => sub a (mem_insert_of_mem ha))) (sub _ (mem_insert_self _ _))

theorem distance (big : 10^30 ≤ k) : (2+4*k)*gap k ≤ 1/k^10 := by
  have kp := pos big
  have b : 6 ≤ k^9 :=
    (le_trans (by norm_num) (huge big)).trans (le_self_pow₀ (base big) (by decide))
  unfold gap
  field_simp
  rw [pow_succ k 9]
  linarith only [mul_le_mul_of_nonneg_right b kp.le,base big]

theorem twice (big : 10^30 ≤ k) : 2*gap k ≤ 1/k^10 :=
  (mul_le_mul_of_nonneg_right (by linarith only [pos big]) (gap_pos big).le).trans (distance big)

theorem determine [Fintype A] (big : 10^30 ≤ k) (ac : (Fintype.card A:ℝ) ≤ k)
    (unit : ∀ y i j, ‖p y i j‖ = 1) (sep : Separated Y p (gap k) R)
    (best : ∀ i ∉ R, ¬Separated Y p (gap k) (insert i R))
    {y t : G} (hy : y ∈ Y) (ht : t ∈ Y)
    (near : ∀ i ∈ R, ∀ j, ‖p y i j-p t i j‖ ≤ 2*gap k) (i : A) (j : B) :
    ‖p y i j-p t i j‖ ≤ 1/k^10 := by
  by_cases hi : i ∈ R
  · exact (near i hi j).trans (twice big)
  obtain ⟨F,hF,T,hT,h⟩ := dependence unit sep (best i hi)
  have gp := gap_pos big
  have est (L : Finset A) (sub : L ⊆ R) :
      ‖prodRow p L y j - prodRow p L t j‖ ≤ k*(2*gap k) := by
    refine le_trans (prod_near (f := fun a => p y a j) (g := fun a => p t a j)
      (fun _ => unit _ _ _) (fun _ => unit _ _ _) (R := L)
      (fun a ha => near a (sub ha) j)) ?_
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_univ L)).trans ac) (by positivity)
  have tri := norm_sub_le_norm_sub_add_norm_sub (p y i j*prodRow p F y j)
    (prodRow p T y j) (p t i j*prodRow p F t j)
  have bridge := norm_sub_le_norm_sub_add_norm_sub (prodRow p T y j)
    (prodRow p T t j) (p t i j*prodRow p F t j)
  rw [norm_sub_rev (prodRow p T t j)] at bridge
  have rev := norm_sub_le_norm_sub_add_norm_sub (p y i j*prodRow p F y j)
    (p t i j*prodRow p F t j) (p t i j*prodRow p F y j)
  have uf : ‖prodRow p F y j‖ = 1 := by simp [prodRow,norm_prod,unit]
  rw [← sub_mul,norm_mul,uf,mul_one,← mul_sub,norm_mul,unit,one_mul,
    norm_sub_rev (prodRow p F t j)] at rev
  refine le_trans ?_ (distance big)
  linarith only [rev,tri,bridge,h y hy j,h t ht j,est F hF,est T hT]

end BabaiDiameter.LogLog.Packing.PhaseRows
