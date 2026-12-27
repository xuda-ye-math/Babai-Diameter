import BabaiDiameter.Foundations.Movement
import BabaiDiameter.Reduction.Scale

set_option autoImplicit false

namespace BabaiDiameter
open Matrix Finset Real
universe u
variable {G : Type u} [Group G] [Fintype G] [Nontrivial G] {S : Finset G}

theorem admissibilize (gen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ A : Finset G, Admissible A ∧ inverseGap S ≤ inverseGap A := by
  classical
  let A := univ.filter fun y => y = 1 ∨ y ∈ S ∨ y⁻¹ ∈ S
  have mem (y : G) : y ∈ A ↔ y = 1 ∨ y ∈ S ∨ y⁻¹ ∈ S := by simp [A]
  have ha : Admissible A := by
    refine ⟨(mem 1).mpr (.inl rfl), ?_, top_unique ?_⟩
    · intro y hy
      rw [mem, inv_inv]
      rcases (mem y).mp hy with rfl|h|h
      · exact Or.inl inv_one
      · exact Or.inr (.inr h)
      · exact Or.inr (.inl h)
    rw [← gen]
    exact Subgroup.closure_mono (show (S : Set G) ⊆ (A : Set G) from
      fun y hy => (mem y).mpr (.inr (.inl hy)))
  refine ⟨A, ha, inv_anti₀ (gap_pos_of_admissible ha) ?_⟩
  · obtain ⟨w, hw, step⟩ := (gap_minimum gen).1
    refine (gap_minimum ha.generates).2 ⟨w, hw, ?_⟩
    intro y hy
    rcases (mem y).mp hy with rfl|h|h
    · simp only [displacement, inv_one, one_mul, sub_self, l2Norm_def]
      simpa using (comparison gen (le_max_left 1 (log (Nat.card G : ℝ))) (le_max_right _ _)).1.le
    · exact step y h
    · simpa only [displacement_inv] using step _ h

noncomputable def baseCost (u B : ℝ) := 10^40 * u * (1 + log B)
noncomputable def slope (u X : ℝ) := 10^5 * u / log (log X)

noncomputable def cost (u X : ℝ) (A : Finset G) :=
  budget (baseCost u (log (Nat.card G : ℝ))) (slope u X) A

theorem cost_bound {u X : ℝ} (hu : 0 < u) (hx : 3 ≤ log X)
    (size : log (Nat.card G : ℝ) ≤ X) (ha : Admissible S) :
    cost u X S ≤ 10^41 * u * log X := by
  have big : 1 ≤ log (log X) :=
    (le_log_iff_exp_le (by linarith)).mpr (exp_one_lt_three.le.trans hx)
  have sl : slope u X ≤ 10^5 * u := div_le_self (by positivity) big
  have sp : 0 < slope u X := div_pos (by positivity) (by linarith)
  have two : (2 : ℝ) ≤ S.card := by
    have h := ha.positive
    have : (1:ℝ) < S.card := (one_lt_exp_iff.mpr h).trans_eq (exp_log
      (Nat.cast_pos.mpr (card_pos.mpr ⟨_,ha.unit⟩)))
    exact_mod_cast (show 2 ≤ S.card from Nat.cast_lt.mp this)
  have hs := Vtlean.NonVN.half_le_log_two.trans (log_le_log (by norm_num) two)
  have bp : 0 < log (Nat.card G : ℝ) := log_pos (by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card)
  have b := log_le_log bp size
  have small : log (log (S.card : ℝ)) ≥ -1 := by
    have a := log_le_log (by norm_num) hs
    rw [one_div, log_inv] at a
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold cost budget
  rw [log_div bp.ne' ha.positive.ne']
  have cap : log (log (Nat.card G : ℝ)) - log (log (S.card : ℝ)) ≤ 1 + log X := by linarith
  have v := (mul_le_mul_of_nonneg_left cap sp.le).trans
    (mul_le_mul_of_nonneg_right sl (by linarith : 0 ≤ 1 + log X))
  unfold baseCost
  have w := mul_le_mul_of_nonneg_left (add_le_add_right b 1) (by positivity : 0 ≤ 10^40 * u)
  linarith [mul_le_mul_of_nonneg_left hx hu.le]

end BabaiDiameter

namespace BabaiDiameter
open Finset Real
universe u

/-- Before invoking classification, minimize the order of any simple group violating the cost. -/
def Violator (u X : ℝ) (n : ℕ) : Prop :=
  ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (_ : IsSimpleGroup G),
    ¬ IsMulCommutative G ∧ Nat.card G = n ∧ log (Nat.card G) ≤ X ∧
    ∃ A : Finset G, Admissible A ∧ exp (cost u X A) < inverseGap A

theorem large_violator (bad : ¬ QuasipolynomialDiameter.{u}) {k : ℝ} (hk : 10^42 ≤ k) :
    ∃ X : ℝ, (∃ m : ℕ, X = m) ∧ 1 ≤ X ∧ k < log X ∧ ∃ n : ℕ, Violator.{u} (k * log X) X n := by
  obtain ⟨G, grp, fin, simple, na, S, gen, scales⟩ :=
    large_witness_of_failure bad (show 1 ≤ k by linarith)
  let _ : Fintype G := Fintype.ofFinite G
  let X : ℝ := scale (Nat.card G)
  obtain ⟨hx, u, hu, up, _, slack⟩ := scales
  have size : log (Nat.card G) ≤ X := Nat.le_ceil _
  have pos : 0 < log (Nat.card G : ℝ) := log_pos (by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card)
  have big : 3 ≤ log X := by change k < log X at hx; linarith
  have xp : 1 ≤ X := le_trans (by norm_num : (1:ℝ) ≤ 3) (big.trans (log_le_self (pos.trans_le size).le))
  refine ⟨X, ⟨scale (Nat.card G), rfl⟩, xp, hx, Nat.card G, G, grp, inferInstance, simple, na, rfl, size, ?_⟩
  obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
  obtain ⟨A, ha, high⟩ := admissibilize gen
  refine ⟨A, ha, ?_⟩
  rw [show k * log X = u from hu.symm]
  by_contra! no
  let D : ℝ := (SimpleGraph.mulCayley (T : Set G)).diam
  have dp : 0 < D := Nat.cast_pos.mpr (Vtlean.FiniteSimple.diam_pos gen)
  have xx : 0 < 64 * X := by positivity
  have b := log_le_log dp ((comparison gen xp size).2.2.trans
      (mul_le_mul_of_nonneg_left (high.trans no) xx.le))
  rw [log_mul xx.ne' (exp_pos _).ne', log_exp, log_mul (by norm_num) (by linarith : X ≠ 0)] at b
  have c := cost_bound up big size ha
  have d := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64)
  have lb : 1 ≤ u := hu.ge.trans' (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ k)
    (by change 1 ≤ log X; linarith))
  have le := mul_le_mul_of_nonneg_right lb (by linarith : 0 ≤ log X)
  have sp := mul_le_mul_of_nonneg_right hk (mul_nonneg up.le (by linarith : 0 ≤ log X))
  change k * (u * log X) < log D at slack
  linarith only [sp, le, d, c, b, big, slack]

end BabaiDiameter

namespace BabaiDiameter
open Finset Real
universe u

def MinimalOrder (u X : ℝ) (n : ℕ) : Prop :=
  ∀ (T : Type u) [Group T] [Fintype T] [IsSimpleGroup T], ¬ IsMulCommutative T →
    Nat.card T < n → ∀ A : Finset T, Admissible A → inverseGap A ≤ exp (cost u X A)

/-- Minimize by natural number, then optimize the generating set inside that finite group. -/
theorem minimal_violator {u X : ℝ} (bad : ∃ n, Violator.{u} u X n) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (_ : IsSimpleGroup G),
      ¬ IsMulCommutative G ∧ log (Nat.card G) ≤ X ∧ MinimalOrder.{u} u X (Nat.card G) ∧
      ∃ S : Finset G, Extremal (baseCost u (log (Nat.card G))) (slope u X) S ∧
        exp (cost u X S) < inverseGap S := by
  classical
  obtain ⟨G, grp, fin, simpG, na, card, size, A, ha, high⟩ := Nat.find_spec bad
  refine ⟨G, grp, fin, simpG, na, size, ?_, ?_⟩
  · intro T groupT finT simpleT noncomm lt A ha
    by_contra! hv
    have logle := (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr lt.le)).trans size
    exact Nat.find_min bad (lt.trans_eq card)
      ⟨T, groupT, finT, simpleT, noncomm, rfl, logle, A, ha, hv⟩
  obtain ⟨S, hs⟩ := exists_extremal (G := G) (baseCost u (log (Nat.card G))) (slope u X)
  refine ⟨S, hs, ?_⟩
  unfold inverseGap at high ⊢
  rw [lt_inv_comm₀ (exp_pos _) (gap_pos_of_admissible ha)] at high
  rw [lt_inv_comm₀ (exp_pos _) (gap_pos_of_admissible hs.1)]
  rw [← one_div, lt_div_iff₀ (exp_pos _)] at high ⊢
  exact (hs.2 A ha).trans_lt high

end BabaiDiameter
