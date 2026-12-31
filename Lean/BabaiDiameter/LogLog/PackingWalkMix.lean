import BabaiDiameter.LogLog.PackingWalkEnergy

/-! Uniform mixing on all small action spaces from a short word. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

variable {G Y : Type} [Group G] [Fintype Y] [MulAction G Y]
  {X : Finset G} {B : ℝ}

private theorem across_orbit (gen : Subgroup.closure (X:Set G) = ⊤)
    (v : Y → ℝ) {δ R : ℝ} (dp : 0 ≤ δ) (size : (Fintype.card Y:ℝ) ≤ R)
    (edge : ∀ x ∈ X, ∀ a : Y, |v a-v (x • a)| ≤ δ) (a : Y) (g : G) :
    |v a-v (g • a)| ≤ R*δ := by
  have step (x : G) (h : x ∈ X ∨ x⁻¹ ∈ X) (b : Y) : |v b-v (x • b)| ≤ δ := by
    rcases h with h | h
    · exact edge x h b
    · simpa only [inv_smul_smul,abs_sub_comm (v (x • b))] using edge x⁻¹ h (x • b)
  obtain ⟨u,hu,e⟩ := Babai.reaches gen size a g
  obtain ⟨l,hl,le,rfl⟩ := (mem_ball_iff ((Nat.cast_nonneg _).trans size)).mp hu
  rw [← e]
  apply le_trans _ (mul_le_mul_of_nonneg_right le dp)
  clear e le hu
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.forall_mem_cons] at hl
    rw [List.prod_cons,mul_smul,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ (v (l.prod • a)) _).trans (add_le_add (ih hl.2) (step x hl.1 _))

set_option maxRecDepth 4096 in
private theorem edge_bound (bp : 1000 ≤ B) {d m H : ℝ}
    (mp : 0 ≤ m) (ds : d ≤ B^12) (ms : m ≤ 2*B^100)
    (hl : B^400 ≤ H) : d*(2/H)*m ≤ (1/B^40)^2 := by
  have b1 : 1 ≤ B := by linarith only [bp]
  have b0 := zero_lt_one.trans_le b1
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hl
  calc
    _ ≤ B^12*(2/B^400)*(2*B^100) :=
      mul_le_mul (mul_le_mul ds (div_le_div_of_nonneg_left (by norm_num) (pow_pos b0 400) hl)
        (by positivity) (pow_nonneg b0.le 12)) ms mp (by positivity)
    _ = 4*B^112/B^400 := by ring
    _ ≤ (1/B^40)^2 := by
      rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      calc
        _ = 4*B^192 := by ring
        _ ≤ B*B^192 := mul_le_mul_of_nonneg_right (by linarith only [bp]) (by positivity)
        _ = B^193 := by ring
        _ ≤ _ := pow_le_pow_right₀ b1 (by decide)

variable [Finite G]

/-- The same word law tests every small action, with no transitivity required. -/
def Mixing (B : ℝ) (μ : Law G) : Prop :=
  ∀ {Y : Type} [Fintype Y] [MulAction G Y], (Fintype.card Y:ℝ) ≤ B^12 →
    ∀ (a : Y) (E : Y → Prop),
      μ.pr (fun g => E (g • a)) ≤ (unif G).pr (fun g => E (g • a)) + 1/B^20

omit [Fintype Y] in
private theorem orbit_average (μ : Law G) (f : Y → ℝ) (a : Y) :
    (unif G).ex (fun g => actMean μ f (g • a)) =
      (unif G).ex (fun g => f (g • a)) := by
  unfold actMean
  rw [Law.ex_comm]
  have e (x : G) : (unif G).ex (fun g => f (x • g • a)) =
      (unif G).ex (fun g => f (g • a)) := by
    simpa only [mul_smul] using ex_unif_comp (law_mul_left x) (fun g => f (g • a))
  simp only [e,Law.ex_const]

set_option maxRecDepth 4096 in
theorem mixing_word (X : Finset G) (bp : 1000 ≤ B) (size : (X.card:ℝ) ≤ B^100)
    (gen : Subgroup.closure (X:Set G) = ⊤) :
    ∃ μ : Law G, μ.support ⊆ ball X (B^401) ∧ Mixing B μ := by
  let S := insert 1 X
  have ne : S.Nonempty := insert_nonempty _ _
  let H := ⌈B^400⌉₊
  have b1 : 1 ≤ B := by linarith only [bp]
  have b0 := zero_lt_one.trans_le b1
  have hp : 0 < H := Nat.ceil_pos.mpr (by positivity)
  have hl : B^400 ≤ (H:ℝ) := Nat.le_ceil _
  let μ := cesaro (unifOn S ne) H hp
  refine ⟨μ,?_,?_⟩
  · have sub : (unifOn S ne).support ⊆ ball X 1 := by
      rw [support_unifOn]
      exact insert_subset (one_ball _ _) (subset_ball le_rfl)
    refine (cesaro_support sub hp).trans (ball_mono ?_)
    have hu : (H:ℝ) < B^400+1 := Nat.ceil_lt_add_one (pow_nonneg b0.le 400)
    rw [pow_succ]
    linarith only [hu,one_le_pow₀ b1 (n := 400),
      mul_le_mul_of_nonneg_left bp (by positivity : 0 ≤ B^400)]
  · intro Y _ _ ds a E
    let f := fun y => if E y then (1:ℝ) else 0
    have lo : ∀ y, 0 ≤ f y := by intro y; unfold f; split <;> norm_num
    have hi : ∀ y, f y ≤ 1 := by intro y; unfold f; split <;> norm_num
    have ms : (S.card:ℝ) ≤ 2*B^100 := by
      have le : (S.card:ℝ) ≤ (X.card:ℝ)+1 := by exact_mod_cast card_insert_le 1 X
      linarith only [le,size,one_le_pow₀ b1 (n := 100)]
    let v := actMean μ f
    have edge (x : G) (hx : x ∈ X) (y : Y) : |v y-v (x • y)| ≤ 1/B^40 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      exact (edge_energy ne hp f lo hi x (mem_insert_of_mem hx) y).trans
        (edge_bound bp (Nat.cast_nonneg _) ds ms hl)
    have cost : B^12*(1/B^40) ≤ 1/B^20 := by
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        ← pow_add]
      exact pow_le_pow_right₀ b1 (by decide)
    have low : v a-1/B^20 ≤ (unif G).ex (fun g => v (g • a)) := by
      apply Law.const_le_ex
      intro g
      have e := (le_abs_self _).trans ((across_orbit gen v (by positivity) ds edge a g).trans cost)
      linarith only [e]
    unfold v at low
    rw [orbit_average] at low
    exact (sub_le_iff_le_add.mp low)

end BabaiDiameter.LogLog.Packing
