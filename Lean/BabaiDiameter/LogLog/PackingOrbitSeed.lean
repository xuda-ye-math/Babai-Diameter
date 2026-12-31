import BabaiDiameter.LogLog.PackingOrbitRate

/-! Add the uncovered vertices to the Bernoulli sample. There is one
choice that covers every vertex and has small total recording cost. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing.Orbit
open Real Finset

theorem seed {I : Type} [Fintype I] {r : ℕ} (rp : 1 ≤ (r:ℝ))
    (P : I → Finset I → Prop) (many : ∀ z, Plenty (P z) r) :
    ∃ T : Finset I, log r * T.card ≤ 5000*(Fintype.card I:ℝ) ∧
      ∀ z, z ∈ T ∨ ∃ A ⊆ T, P z A := by
  classical
  let μ := draw I (probability r)
  let take (z : I) (x : I → Bool) := (x z = true ∨ Miss (P z) ∅ x)
  let T (x : I → Bool) := univ.filter fun z => take z x
  obtain ⟨h0,h1,hp⟩ := probability_bound rp
  have cost (z : I) : log r * μ.pr (take z) ≤ 5000 := by
    have eq : μ.pr (fun x => x z = true) = probability r :=
      (Law.pr_pi_apply (fun _ : I => coin (probability r)) z (· = true)).trans (pr_coin h0 h1)
    apply (mul_le_mul_of_nonneg_left
      (μ.pr_or_le (fun x => x z = true) (Miss (P z) ∅)) (log_nonneg rp)).trans
    rw [eq,mul_add]
    exact (add_le_add hp (miss_cost rp (many z))).trans (by norm_num)
  have expectation : μ.ex (fun x => log r * (T x).card) ≤ 5000*(Fintype.card I:ℝ) := by
    have count (x : I → Bool) : ((T x).card:ℝ) =
        ∑ z, if take z x then (1:ℝ) else 0 := (sum_boole _ _).symm
    simp only [count]
    rw [Law.ex_const_mul,Law.ex_sum μ univ (fun z x => if take z x then (1:ℝ) else 0),
      mul_sum]
    calc
      _ ≤ ∑ _z : I, (5000:ℝ) := by
        apply sum_le_sum
        intro z _
        simpa only [Law.pr_eq] using cost z
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  obtain ⟨x,hx⟩ := μ.exists_le_ex (fun x => log r * (T x).card)
  refine ⟨T x,hx.trans expectation,?_⟩
  intro z
  by_cases h : Miss (P z) ∅ x
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,Or.inr h⟩)
  · right
    unfold Miss at h
    push Not at h
    obtain ⟨A,_,good,sub⟩ := h
    exact ⟨A,fun y hy => mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp (sub hy)).2⟩,good⟩

end BabaiDiameter.LogLog.Packing.Orbit
