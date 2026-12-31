import BabaiDiameter.Models.Budgets

/-! Local binary packing. After k doublings all the products still have
length at most k times the test radius. Only the volume of that ball
at the final depth is needed. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Window
open Real Finset Vtlean.NonVN
variable {G : Type} [Group G] {ι : Type*} {n : ℕ} {δ ε X R : ℝ} {A : Finset G}

theorem determining_tests (m : ι → G → ℝ) (unit : ∀ i, m i 1 = 0)
    (subadd : ∀ i x y, m i (x*y) ≤ m i x + m i y) (symm : ∀ i x, m i x⁻¹ = m i x)
    (rp : 0 ≤ R) (order : (ball A (n*R)).card < 2^n)
    (nn : 0 ≤ δ) (gap : 2*n*δ ≤ ε) :
    ∃ T : Finset ι, T.card < n ∧
      ∀ x ∈ ball A R, (∀ i ∈ T, m i x ≤ δ) → ∀ j, m j x ≤ ε := by
  classical
  by_contra! fail
  have pack (k : ℕ) (T : Finset ι) (room : T.card+k ≤ n) :
      ∃ S : Finset G, S ⊆ ball A (k*R) ∧ 2^k ≤ S.card ∧ ∀ x ∈ S, ∀ i ∈ T, m i x ≤ k*δ := by
    induction k generalizing T with
    | zero =>
      refine ⟨{1},singleton_subset_iff.mpr (one_ball _ _),by simp,?_⟩
      intro x hx i _
      rw [mem_singleton.mp hx,unit,Nat.cast_zero,zero_mul]
    | succ k ih =>
      obtain ⟨x,hx,small,i,large⟩ := fail T (by omega)
      obtain ⟨S,sub,big,close⟩ := ih (insert i T) (by have := card_insert_le i T; omega)
      let B := S.image (fun y => x*y)
      have eq : B.card = S.card := card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
      have dj : Disjoint S B := by
        refine disjoint_left.mpr ?_
        intro z hz hb
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
        have xy := subadd i (x*y) y⁻¹
        rw [mul_inv_cancel_right,symm] at xy
        have kn : (k:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
        linarith only [large,xy,close _ hz _ (mem_insert_self i T),
          close _ hy _ (mem_insert_self i T),gap,mul_le_mul_of_nonneg_right kn nn]
      refine ⟨S ∪ B,?_,?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul,add_comm]
        apply union_subset (sub.trans (ball_mono (le_add_of_nonneg_left rp)))
        intro z hz
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        exact mem_ball_mul rp (by positivity) hx (sub hy)
      · rw [card_union_of_disjoint dj,eq,← two_mul,pow_succ']
        exact Nat.mul_le_mul_left 2 big
      · intro z hz j hj
        rw [Nat.cast_succ,add_mul,one_mul]
        rcases mem_union.mp hz with h|h
        · exact (close _ h _ (mem_insert_of_mem hj)).trans (le_add_of_nonneg_right nn)
        obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        rw [add_comm]
        exact (subadd _ _ _).trans (add_le_add (small _ hj) (close _ hy _ (mem_insert_of_mem hj)))
  obtain ⟨S,sub,big,_⟩ := pack n ∅ (by simp)
  exact order.not_ge (big.trans (card_le_card sub))

omit [Group G] in
theorem binary {D : Finset G} (ne : D.Nonempty) (xp : 0 < X) (size : log (D.card:ℝ) ≤ X) :
    D.card < 2^⌈2*X⌉₊ := by
  have p : 0 < (⌈2*X⌉₊:ℝ) := (by positivity : 0 < 2*X).trans_le (Nat.le_ceil _)
  have high : log (D.card:ℝ) < log ((2:ℝ)^⌈2*X⌉₊) := by
    rw [log_pow]
    linarith only [size,mul_lt_mul_of_pos_left log_two_gt_d9 p,Nat.le_ceil (2*X),xp]
  exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr (card_pos.mpr ne)) (by positivity)).mp high

theorem test_count {k : ℝ} (reg : Regime k X)
    (vol : log ((ball A (radiusScale k X^3)).card:ℝ) ≤ X) :
    (ball A ((⌈2*X⌉₊:ℝ)*radiusScale k X^2)).card < 2^⌈2*X⌉₊ := by
  have xp := reg.positive
  have le : (⌈2*X⌉₊:ℝ) ≤ radiusScale k X := by
    apply le_trans _ (reg.dominates_fixed (show 2 ≤ 10^20 by norm_num))
    nlinarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*X),reg.large]
  have fit : (⌈2*X⌉₊:ℝ)*radiusScale k X^2 ≤ radiusScale k X^3 := by
    rw [pow_succ' (radiusScale k X) 2]
    exact mul_le_mul_of_nonneg_right le (sq_nonneg _)
  exact lt_of_le_of_lt (card_le_card (ball_mono fit)) (binary ⟨1,one_ball _ _⟩ reg.positive vol)

end BabaiDiameter.LogLog.Window
