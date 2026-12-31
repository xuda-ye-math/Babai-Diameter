import BabaiDiameter.LogLog.QuantumGrowth
import BabaiDiameter.Foundations.Balls
import Shared.Probability.Uniform
import Shared.Probability.Distance

/-! A common uniform law nearly invariant under all short left translations
in a fixed subgroup. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {G : Type} [Group G]

def subgroupBall (V : BallSystem G) (J : Subgroup G) (r : ℝ) : Finset G := by
  classical
  exact (V.sets r).filter fun g => g ∈ J

theorem subgroupBall_mem {V : BallSystem G} {J : Subgroup G} {r : ℝ} {g : G} :
    g ∈ subgroupBall V J r ↔ g ∈ J ∧ g ∈ V.sets r := by
  classical
  simp only [subgroupBall,Finset.mem_filter,and_comm]

theorem subgroupBall_nonempty (V : BallSystem G) (J : Subgroup G) {r : ℝ} (hr : 0 ≤ r) :
    (subgroupBall V J r).Nonempty :=
  ⟨1,subgroupBall_mem.mpr ⟨J.one_mem,V.one hr⟩⟩

theorem subgroupBall_mono (V : BallSystem G) (J : Subgroup G) {r t : ℝ} (le : r ≤ t) :
    subgroupBall V J r ⊆ subgroupBall V J t := by
  intro g h
  obtain ⟨j,b⟩ := subgroupBall_mem.mp h
  exact subgroupBall_mem.mpr ⟨j,V.mono le b⟩

theorem translation_bound {R T : Finset G} {x : G} {ε : ℝ} (r : R.Nonempty)
    (sub : R ⊆ T) (shift : ∀ g ∈ R, x * g ∈ T)
    (size : (T.card:ℝ) ≤ (1+ε)*R.card) :
    statDist ((unifOn R r).map (fun g => x * g)) (unifOn R r) ≤ ε := by
  classical
  apply statDist_le_iff.mpr
  apply close_of_pr_le
  intro E
  have p : (0:ℝ) < R.card := Nat.cast_pos.mpr (Finset.card_pos.mpr r)
  have a : (R.filter (fun g => E (x*g))).card ≤ (T.filter E).card := by
    rw [← Finset.card_image_of_injective _ (show Function.Injective (fun g => x * g)
      from fun _ _ h => mul_left_cancel h)]
    apply Finset.card_le_card
    intro g h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨m,e⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨shift y m,e⟩
  have b : (R.filter (fun g => ¬ E g)).card ≤ (T.filter (fun g => ¬ E g)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ sub)
  have cmp : ((R.filter (fun g => E (x*g))).card:ℝ) + R.card ≤ T.card + (R.filter E).card := by
    exact_mod_cast show (R.filter (fun g => E (x*g))).card + R.card ≤ T.card + (R.filter E).card by
      have rcount := Finset.card_filter_add_card_filter_not (s:=R) E
      have tcount := Finset.card_filter_add_card_filter_not (s:=T) E
      omega
  rw [Law.pr_map,pr_unifOn,pr_unifOn,div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
  linarith only [cmp,size]

variable [Fintype G] {P : ℝ}

theorem translation (V : BallSystem G) (J : Subgroup G) (large : 10^30 ≤ P)
    (size : log (Nat.card G) ≤ P) :
    ∃ t : ℕ, P^100 ≤ (t:ℝ) ∧ (t:ℝ) ≤ P^110 ∧
      ∃ h : (subgroupBall V J t).Nonempty, ∀ x ∈ J, x ∈ V.sets (P^100) →
        statDist ((unifOn _ h).map fun g => x * g) (unifOn _ h) ≤ 1/P^7 := by
  let f (r : ℝ) := ((subgroupBall V J r).card:ℝ)
  have lower (r : ℝ) (hr : 0 ≤ r) : 1 ≤ f r := by
    unfold f
    exact_mod_cast show 1 ≤ (subgroupBall V J r).card from
      Finset.card_pos.mpr (subgroupBall_nonempty V J hr)
  have upper (r : ℝ) (hr : 0 ≤ r) : log (f r) ≤ P := by
    apply le_trans _ size
    apply Real.log_le_log (zero_lt_one.trans_le (lower r hr))
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have mono : Monotone f := fun _ _ le =>
    Nat.cast_le.mpr (Finset.card_le_card (subgroupBall_mono V J le))
  obtain ⟨t,lo,up,b⟩ := slow_radius large f lower upper mono
  have hp : 0 ≤ P^100 := by positivity
  refine ⟨t,lo,up,subgroupBall_nonempty V J (Nat.cast_nonneg _),?_⟩
  intro x hx xb
  apply translation_bound _ (subgroupBall_mono V J (le_add_of_nonneg_right hp)) _ b
  intro g hg
  obtain ⟨hj,hb⟩ := subgroupBall_mem.mp hg
  exact subgroupBall_mem.mpr ⟨J.mul_mem hx hj,
    V.mono (le_of_eq (add_comm _ _)) (V.mul hp (Nat.cast_nonneg t) xb hb)⟩

end BabaiDiameter.LogLog.Quantum
