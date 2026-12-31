import BabaiDiameter.LogLog.PackingCodes
import BabaiDiameter.LogLog.QuantumRows

/-! Correcting two phase observations while keeping a common input. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace Conj

variable {G I J : Type} {k d M T : ℝ}

private theorem normalize_rows [Fintype J] (μ ν : Law J) (W : J → J → ℝ)
    (nn : ∀ i j, 0 ≤ W i j) (row : ∀ i, ∑ j, W i j = μ.mass i)
    (col : ∀ j, ∑ i, W i j = ν.mass j) :
    ∃ K : J → Law J, μ.bind K = ν ∧ ∀ i j, μ.mass i * (K i).mass j = W i j := by
  have each (i : J) : ∃ κ : Law J, ∀ j, μ.mass i * κ.mass j = W i j := by
    by_cases h : μ.mass i = 0
    · refine ⟨ν, fun j => ?_⟩
      rw [h,zero_mul]
      exact le_antisymm (nn i j) ((single_le_sum (f := W i) (fun l _ => nn i l)
        (mem_univ j)).trans_eq ((row i).trans h))
    have p := lt_of_le_of_ne (μ.mass_nonneg i) (Ne.symm h)
    refine ⟨Law.ofMass (fun j => W i j / μ.mass i)
      (fun j => div_nonneg (nn i j) p.le) (by rw [← sum_div,row,div_self h]), fun j => ?_⟩
    rw [Law.mass_ofMass,mul_div_cancel₀ _ h]
  choose K eq using each
  refine ⟨K,Law.ext_mass (fun j => ?_),eq⟩
  rw [Law.mass_bind,Law.ex_eq_sum_mass]
  simp only [eq,col]

private theorem match_mass [Fintype J] (μ ν : Law J) {ε : ℝ}
    (close : ∀ E : J → Prop, μ.pr E - ν.pr E ≤ ε) :
    ∃ K : J → Law J, μ.bind K = ν ∧ μ.ex (fun i => (K i).pr (fun j => ¬ j = i)) ≤ ε := by
  let a i := min (μ.mass i) (ν.mass i)
  let r i := μ.mass i - a i
  let s i := ν.mass i - a i
  let z := 1 - ∑ i, a i
  have rn (i : J) : 0 ≤ r i := sub_nonneg.mpr (min_le_left _ _)
  have sn (i : J) : 0 ≤ s i := sub_nonneg.mpr (min_le_right _ _)
  have rs : ∑ i, r i = z := by simp only [r,z,sum_sub_distrib,Law.sum_mass]
  have ss : ∑ i, s i = z := by simp only [s,z,sum_sub_distrib,Law.sum_mass]
  have zp : 0 ≤ z := rs ▸ sum_nonneg (fun i _ => rn i)
  have rz (i : J) (h : z = 0) : r i = 0 :=
    le_antisymm ((single_le_sum (fun j _ => rn j) (mem_univ i)).trans_eq (rs.trans h)) (rn i)
  have sz (i : J) (h : z = 0) : s i = 0 :=
    le_antisymm ((single_le_sum (fun j _ => sn j) (mem_univ i)).trans_eq (ss.trans h)) (sn i)
  let W (i j : J) := (if j = i then a i else 0) + r i*s j/z
  have extra (i j : J) := div_nonneg (mul_nonneg (rn i) (sn j)) zp
  have nn (i j : J) : 0 ≤ W i j := by
    refine add_nonneg ?_ (extra i j)
    split
    · exact le_min (μ.mass_nonneg i) (ν.mass_nonneg i)
    exact le_rfl
  have row (i : J) : ∑ j, W i j = μ.mass i := by
    simp only [W,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← sum_div,← mul_sum,ss]
    have : r i*z/z = r i := by
      by_cases h : z = 0
      · rw [rz i h,zero_mul,zero_div]
      exact mul_div_cancel_right₀ _ h
    rw [this]
    exact add_sub_cancel _ _
  have col (j : J) : ∑ i, W i j = ν.mass j := by
    simp only [W,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← sum_div,← sum_mul,rs]
    have : z*s j/z = s j := by
      by_cases h : z = 0
      · rw [sz j h,mul_zero,zero_div]
      exact mul_div_cancel_left₀ _ h
    rw [this]
    exact add_sub_cancel _ _
  obtain ⟨K,eq,e⟩ := normalize_rows μ ν W nn row col
  refine ⟨K,eq,?_⟩
  have loss : z ≤ ε := by
    have h := close (fun i => ν.mass i < μ.mass i)
    rw [Law.pr_eq_sum,Law.pr_eq_sum,← sum_sub_distrib,sum_filter] at h
    rw [← rs]
    refine le_trans (le_of_eq (sum_congr rfl (fun i _ => ?_))) h
    dsimp only [r,a]
    split
    · next l => rw [min_eq_right l.le]
    · next l => rw [min_eq_left (le_of_not_gt l),sub_self]
  rw [Law.ex_eq_sum_mass]
  apply le_trans _ loss
  rw [← rs]
  apply sum_le_sum
  intro i _
  rw [Law.pr_not,← Law.mass_def,mul_sub,mul_one,e]
  refine sub_le_sub_left ?_ _
  simpa only [W,ite_true] using le_add_of_nonneg_right (a := a i) (extra i i)

private theorem finite_labels [Fintype J] (μ : Law I) (a b : I → J) {ε : ℝ}
    (close : ∀ E : J → Prop, μ.pr (fun i => E (a i)) - μ.pr (fun i => E (b i)) ≤ ε) :
    ∃ K : I → Law I, μ.bind K = μ ∧ μ.ex (fun i => (K i).pr (fun j => b j ≠ a i)) ≤ ε := by
  obtain ⟨R,eq,fail⟩ := match_mass (μ.map a) (μ.map b) (ε := ε) (fun E => by
    simpa only [Law.pr_map] using close E)
  let S := fun y => μ.cond (fun j => b j = y)
  refine ⟨fun i => (R (a i)).bind S,?_,?_⟩
  · rw [← Law.map_bind μ a (fun i => (R i).bind S),← Law.bind_bind,eq]
    exact Law.map_bind_cond μ b
  rw [Law.ex_map] at fail
  refine le_trans (μ.ex_mono_support ?_) fail
  intro i hi
  rw [Law.pr_bind,Law.pr_eq]
  apply Law.ex_mono_support
  intro y hy
  have hb : y ∈ (μ.map b).support := by
    rw [← eq]
    exact Law.mem_support_bind.mpr ⟨a i,Law.mem_support_map.mpr ⟨i,hi,rfl⟩,hy⟩
  have p := Law.mass_pos hb
  rw [Law.mass_map] at p
  split
  · exact Law.pr_le_one _ _
  · next h =>
      have e := not_not.mp h
      rw [← e]
      change (S y).pr (fun j => ¬ b j = y) ≤ 0
      rw [Law.pr_not,show (S y).pr (fun j => b j = y) = 1 from Law.pr_cond_self p,sub_self]

theorem correct [Fintype I] (μ : Law I) (a b : I → J) {ε : ℝ}
    (close : ∀ E : J → Prop, μ.pr (fun i => E (a i)) - μ.pr (fun i => E (b i)) ≤ ε) :
    ∃ K : I → Law I, μ.bind K = μ ∧ μ.ex (fun i => (K i).pr (fun j => b j ≠ a i)) ≤ ε := by
  let F := univ.image a ∪ univ.image b
  let A : I → F := fun i => ⟨a i,mem_union_left _ (mem_image_of_mem a (mem_univ i))⟩
  let B : I → F := fun i => ⟨b i,mem_union_right _ (mem_image_of_mem b (mem_univ i))⟩
  have c (E : F → Prop) :
      μ.pr (fun i => E (A i)) - μ.pr (fun i => E (B i)) ≤ ε := by
    have h := close (fun j => ∃ x : F, x.val = j ∧ E x)
    have e (x : F) : (∃ y : F, y.val = x.val ∧ E y) ↔ E x := by
      simp only [Subtype.val_inj,exists_eq_left]
    change μ.pr (fun i => ∃ x : F, x.val = (A i).val ∧ E x) -
      μ.pr (fun i => ∃ x : F, x.val = (B i).val ∧ E x) ≤ ε at h
    simpa only [e] using h
  obtain ⟨K,eq,l⟩ := finite_labels μ A B c
  refine ⟨K,eq,?_⟩
  simpa only [B,A,ne_eq,Subtype.mk.injEq] using l

theorem triple (μ : Law I) (a b c : I → J) {ε : ℝ}
    (ha : ∀ E : J → Prop, μ.pr (fun i => E (a i)) - μ.pr (fun i => E (b i)) ≤ ε)
    (hc : ∀ E : J → Prop, μ.pr (fun i => E (c i)) - μ.pr (fun i => E (b i)) ≤ ε)
    [Fintype I] :
    ∃ ν : Law (I × I × I), ν.map Prod.fst = μ ∧ ν.map (fun x => x.2.1) = μ ∧
    ν.map (fun x => x.2.2) = μ ∧ ν.pr (fun x => b x.2.1 ≠ a x.1) ≤ ε ∧
      ν.pr (fun x => b x.2.2 ≠ c x.1) ≤ ε := by
  obtain ⟨K,hK,lK⟩ := correct μ a b ha
  obtain ⟨L,hL,lL⟩ := correct μ c b hc
  let ν := μ.bind (fun i => ((K i).prod (L i)).map (fun y => (i,y)))
  have ex (φ : I × I × I → ℝ) :
      ν.ex φ = μ.ex (fun i => (K i).ex (fun j => (L i).ex (fun l => φ (i,j,l)))) := by
    simp only [ν,Law.ex_bind,Law.ex_map,Law.ex_prod]
  refine ⟨ν,?_,?_,?_,?_,?_⟩
  · apply Law.ext_mass
    intro i
    simp only [Law.mass_def,Law.pr_eq,Law.ex_map,ex]
    refine μ.ex_congr (fun j => ?_)
    rw [show (fun _ : I => (L j).ex (fun _ => if j = i then 1 else 0)) = (fun _ => if j = i then 1 else 0) from funext (fun _ => Law.ex_const (L j) _)]
    exact Law.ex_const (K j) _
  · refine Eq.trans ?_ hK
    apply Law.ext_mass
    intro i
    simp only [Law.mass_def,Law.pr_eq,Law.ex_map,ex,Law.ex_bind]
    exact μ.ex_congr (fun j => (K j).ex_congr (fun v => Law.ex_const (L j) (if v = i then 1 else 0)))
  · refine Eq.trans ?_ hL
    apply Law.ext_mass
    intro i
    simp only [Law.mass_def,Law.pr_eq,Law.ex_map,ex,Law.ex_bind]
    exact μ.ex_congr (fun j => Law.ex_const (K j) ((L j).ex (fun v => if v = i then 1 else 0)))
  · simp only [Law.pr_eq,ex] at lK ⊢
    exact le_trans (le_of_eq (μ.ex_congr fun i =>
      (K i).ex_congr (fun v => Law.ex_const (L i) (if b v ≠ a i then 1 else 0)))) lK
  · simp only [Law.pr_eq,ex] at lL ⊢
    exact le_trans (le_of_eq (μ.ex_congr fun i => Law.ex_const (K i) ((L i).ex (fun v => if b v ≠ c i then 1 else 0)))) lL

end Conj
end BabaiDiameter.LogLog.Packing
