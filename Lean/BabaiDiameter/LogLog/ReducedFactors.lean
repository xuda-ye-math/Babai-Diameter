import BabaiDiameter.LogLog.ReducedFactorsWeight

/-! Reduction of the whole product, including the empty product. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog
open Real Finset ReducedFactors
attribute [local instance] Block.grp Block.fin Block.simple

namespace ReducedFactors

theorem log_product {ι : Type} [Fintype ι] (T : ι → Type)
    [∀ i, Group (T i)] [∀ i, Finite (T i)] :
    log (Nat.card (∀ i, T i)) = ∑ i, log (Nat.card (T i)) := by
  rw [Nat.card_pi, Nat.cast_prod, log_prod (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

theorem aggregate {ι : Type} [Fintype ι] {T : ι → Type}
    [∀ i, Group (T i)] [∀ i, Finite (T i)] (b : ∀ i, Block (T i))
    {H : ℝ} (eq : H = ∑ i, (b i).weight) :
    (Nat.card ι : ℝ) ≤ 2 * H ∧
    log (Nat.card (∀ i, T i)) + log ((Nat.card ι).factorial : ℝ) ≤ 1000 * H * log (2 + H) ∧
    ∀ i (n : ℕ), 5 ≤ n → Nonempty (T i ≃* alternatingGroup (Fin n)) → (n : ℝ) ≤ 20 * H := by
  have nn : 0 ≤ H := eq.symm ▸ sum_nonneg fun i _ => (b i).nonneg
  have le (i : ι) : (b i).weight ≤ H := by
    rw [eq]
    exact single_le_sum (fun j _ => (b j).nonneg) (mem_univ i)
  have count : (Nat.card ι : ℝ) ≤ 2 * H := by
    rw [Nat.card_eq_fintype_card, eq, mul_sum]
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using
      sum_le_sum (s := univ) (fun i _ => (b i).lower)
  refine ⟨count, ?_, fun i n hn e =>
    ((b i).degree hn e).trans (mul_le_mul_of_nonneg_left (le i) (by norm_num))⟩
  have t := sum_le_sum (s := univ) (fun i _ => (b i).cost (le i))
  rw [← log_product T, ← sum_mul, ← mul_sum, ← eq] at t
  have l : 0 ≤ log (2 + H) := by linarith [half nn]
  have u := (factorial_cost nn (show (Nat.card ι : ℝ) ≤ 20 * H by linarith)).trans
    (mul_le_mul_of_nonneg_right count (by positivity))
  linarith [mul_nonneg nn l]

end ReducedFactors

theorem reduce_factors {ι : Type} [Finite ι] (T : ι → Type) [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
    (na : ∀ i, ¬ IsMulCommutative (T i)) :
    ∃ (κ : Type) (_ : Finite κ) (V : κ → Type) (_ : ∀ j, Group (V j))
      (_ : ∀ j, Finite (V j)) (_ : ∀ j, IsSimpleGroup (V j)) (e : (∀ j, V j) →* (∀ i, T i)),
      Function.Injective e ∧ (∀ j, ¬ IsMulCommutative (V j)) ∧
      (∀ j, ¬ IsAlternatingCopy (V j) ∨ Nat.card (V j) ≤ 60) ∧
      (∀ i, ¬ IsAlternatingCopy (T i) → ∃ j, Nonempty (T i ≃* V j)) ∧
      (let H := log (Nat.card (∀ j, V j) : ℝ)
       (Nat.card ι : ℝ) ≤ 2 * H ∧
       log (Nat.card (∀ i, T i) : ℝ) + log ((Nat.card ι).factorial : ℝ) ≤ 1000 * H * log (2 + H) ∧
       ∀ i (n : ℕ), 5 ≤ n → Nonempty (T i ≃* alternatingGroup (Fin n)) → (n : ℝ) ≤ 20 * H) := by
  let := Fintype.ofFinite ι
  let b (i : ι) := Classical.choice (block_exists (na i))
  let κ := Σ i : ι, Fin (b i).count
  let V (j : κ) := (b j.1).V
  let e : (∀ j, V j) →* (∀ i, T i) := {
    toFun := fun x i => (b i).emb (fun k => x ⟨i, k⟩)
    map_one' := funext fun i => (b i).emb.map_one
    map_mul' := fun x y => funext fun i =>
      map_mul (b i).emb (fun k => x ⟨i, k⟩) (fun k => y ⟨i, k⟩) }
  refine ⟨κ, inferInstance, V, fun j => (b j.1).grp, fun j => (b j.1).fin,
    fun j => (b j.1).simple, e, ?_, fun j => (b j.1).noncomm, fun j => (b j.1).small, ?_, ?_⟩
  · intro x y h
    funext j
    obtain ⟨i, k⟩ := j
    exact congrFun ((b i).inj (show (b i).emb (fun k => x ⟨i, k⟩) =
      (b i).emb (fun k => y ⟨i, k⟩) from congrFun h i)) k
  · intro i hi
    exact ⟨⟨i, ⟨0, (b i).pos⟩⟩, ((b i).retain hi).2⟩
  · apply aggregate b
    let curry : (∀ j, V j) ≃ (∀ i, Fin (b i).count → (b i).V) :=
      Equiv.piCurry (fun i (_ : Fin (b i).count) => (b i).V)
    rw [Nat.card_congr curry, log_product]
    exact sum_congr rfl fun i _ => (b i).order

end BabaiDiameter.LogLog
