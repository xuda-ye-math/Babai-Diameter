import BabaiDiameter.LogLog.LocalVisibleTable

/-! Short lifts of permutation words and the mass of the moved blocks.
The same exact local map controls the derived length of the image. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Subgroup Blocks Real Vtlean.NonVN
open scoped Classical commutatorElement

theorem lift_permutation {G K : Type} [Group G] [Group K] [Finite G] [Finite K]
    [DecidableEq K] {F : Finset G} {σ : G → K} {R r : ℝ}
    (law : Lifts.Exact F R σ) (rn : 0 ≤ r) (le : r ≤ R) (g : K)
    (hg : g ∈ ball (F.image σ) r) : ∃ x ∈ ball F r, σ x = g := by
  let S := Lifts.letters F σ
  let p := Lifts.second F σ
  have lift (x : K) (hx : x ∈ F.image σ) : ∃ z ∈ S, p z = x := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hz,_,e⟩ := Lifts.lift F σ hy
    exact ⟨z,hz,e⟩
  obtain ⟨w,hw,b,rfl⟩ := (mem_ball_iff rn).mp hg
  suffices ∃ z ∈ ball S w.length, p z = w.prod by
    obtain ⟨z,hz,e⟩ := this
    exact ⟨_,Lifts.projects rn (ball_mono b hz),(law.check (ball_mono (b.trans le) hz)).trans e⟩
  clear hg b
  induction w with
  | nil => exact ⟨1,one_ball _ _,map_one p⟩
  | cons x w ih =>
    rw [List.forall_mem_cons] at hw
    obtain ⟨z,hz,ez⟩ := ih hw.2
    have step : ∃ t ∈ ball S 1, p t = x := by
      rcases hw.1 with h|h
      · obtain ⟨t,ht,et⟩ := lift x h
        exact ⟨t,subset_ball le_rfl ht,et⟩
      obtain ⟨t,ht,et⟩ := lift _ h
      exact ⟨t⁻¹,mem_ball_inv (subset_ball le_rfl ht),by rw [map_inv,et,inv_inv]⟩
    obtain ⟨t,ht,et⟩ := step
    rw [List.length_cons,Nat.cast_succ,add_comm]
    exact ⟨t*z,mem_ball_mul zero_le_one (Nat.cast_nonneg _) ht hz,by rw [map_mul,et,ez,List.prod_cons]⟩

private theorem perm_order {J : Type} [Fintype J] [Nonempty J] {P : ℝ}
    (lo : 1 ≤ P) (size : (Fintype.card J:ℝ) ≤ P) : log (Nat.card (Equiv.Perm J)) ≤ P^5 := by
  have jp : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Nat.card_perm,Nat.card_eq_fintype_card]
  apply (log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_le.mpr (Nat.factorial_le_pow _))).trans
  rw [Nat.cast_pow,log_pow]
  apply le_trans _ (pow_le_pow_right₀ lo (by decide : 2 ≤ 5))
  rw [sq]
  exact (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos jp).trans
    (by linarith only [size] : (Fintype.card J:ℝ)-1 ≤ P)) jp.le).trans
    (mul_le_mul_of_nonneg_right size (zero_le_one.trans lo))

theorem movement {G I J : Type} [Group G] [Finite G] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {F : Finset G} {P : ℝ} {M : G → Matrix I I ℂ}
    {D : Subgroup G} {e : I → J} {σ : G → Equiv.Perm J} {χ : J → G → ℂˣ}
    (h : Columns.Setting (wordBalls F) 1 P D M e σ χ)
    (frob : ∀ g ∈ ball F (P^300), g ≠ 1 → (Fintype.card I:ℝ) ≤ (M g-1).frobeniusNorm^2)
    (adm : Admissible F) {m : ℕ} (stop : Layers.term (⊤ : Subgroup G) m = ⊥)
    (cost : (4:ℝ)^m ≤ P) :
    let T := F.image σ
    let w := fun i => (Blocks.dim e i:ℝ)/Fintype.card I
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ g ∈ Subgroup.closure (T:Set (Equiv.Perm J)), ∀ i, w (g i) = w i) ∧
    (∀ g ∈ ball T (P^20), g ≠ 1 → 1/10 ≤ ∑ i, if g i=i then 0 else w i) ∧
    (log (Nat.card (Equiv.Perm J)) ≤ P^5) ∧
    (Layers.term (Subgroup.closure (T:Set (Equiv.Perm J))) m = ⊥) := by
  intro T w
  have : Nonempty I := h.chart.model.dimension
  have : Nonempty J := Nonempty.map e ‹Nonempty I›
  have ip : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have fit : F ⊆ (wordBalls F).sets 1 := subset_ball le_rfl
  have law := h.toSystem.toAction.exactOn fit
  have size := perm_order h.chart.one ((Nat.cast_le.mpr (Detection.card h)).trans h.chart.size)
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) ip.le,?_,?_,?_,size,?_⟩
  · unfold w
    rw [← Finset.sum_div,← Nat.cast_sum,dim_sum,div_self ip.ne']
  · intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
      have short : Within (wordBalls F) 1 P 90 x := by
        rw [Within,one_mul]
        exact subset_ball (one_le_pow₀ h.chart.one) hx
      intro i
      unfold w
      rw [h.toSystem.toAction.dimensions short]
    | one => exact fun _ => rfl
    | mul g k _ _ ig ik => exact fun i => (ig (k i)).trans (ik i)
    | inv g _ ig =>
      intro i
      exact (ig (g⁻¹ i)).symm.trans (by rw [← Equiv.Perm.mul_apply,mul_inv_cancel]; rfl)
  · intro g hg ne
    obtain ⟨x,hx,rfl⟩ := lift_permutation law (pow_nonneg h.chart.Ypos.le _)
      (pow_le_pow_right₀ h.chart.one (by decide)) g hg
    have short : Within (wordBalls F) 1 P 90 x := by
      rw [Within,one_mul]
      exact ball_mono (pow_le_pow_right₀ h.chart.one (by decide)) hx
    obtain ⟨y,_,_,nz,b,disp⟩ := h.toSystem.toAction.witness short ne
    have z : ⁅x,y⁆ ∈ ball F (P^300) := by
      have t := h.chart.mono b (by decide : 120 ≤ 300)
      rwa [Within,one_mul] at t
    have moved :
        (∑ i, if σ x i = i then 0 else w i) =
          Blocks.weight e (fun i => σ x i ≠ i) / Fintype.card I := by
      rw [weight_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : σ x i = i <;> simp [w,hi]
    have tiny : Diagonal.tiny P 20 ≤ 1/2 :=
      (Diagonal.tiny_one h.chart.one (by decide)).trans
        (one_div_le_one_div_of_le (by norm_num) h.chart.two)
    have il : 1 ≤ (Fintype.card I:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    rw [moved,le_div_iff₀ ip]
    linarith only [il,tiny,disp,frob _ z nz]
  · unfold T
    rw [Finset.coe_image]
    exact local_solubility law ⟨1,adm.unit⟩ (by rwa [adm.generates])
      (size.trans (pow_le_pow_right₀ h.chart.one (by decide)))
      (by linarith only [h.chart.large]) cost

end BabaiDiameter.LogLog.Depth
