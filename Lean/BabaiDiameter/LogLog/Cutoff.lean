import BabaiDiameter.LogLog.ScaleSize

/-! A nonnegative cutoff on the original group. The extra shell in the
doubling estimate holds the support of the first differences. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Matrix Finset Real Vtlean.NonVN Vtlean.FiniteSimple
variable {G : Type*} [Group G] [Fintype G]

structure Cutoff (A : Finset G) (P : ℝ) where
  v : G → ℝ
  nn : ∀ g, 0 ≤ v g
  supp : ∀ g, g ∉ ball A (P^5) → v g = 0
  norm : P^3 ≤ l2Norm v
  move : ∀ g ∈ A, displacement v g ≤ 1

theorem cone [Nontrivial G] {A : Finset G} (gen : Subgroup.closure (A:Set G) = ⊤)
    {b R : ℝ} (hb : 1 ≤ b) (hr : 0 ≤ R)
    (dbl : ((ball A (R + 2*b)).card:ℝ) ≤ 2 * ((ball A R).card:ℝ)) :
    ∃ v : G → ℝ, (∀ g, 0 ≤ v g) ∧ (∀ g, g ∉ ball A (R + 2*b) → v g = 0) ∧
      b/2 ≤ l2Norm v ∧ ∀ g ∈ A, displacement v g ≤ 1 := by
  classical
  have bp : 0 < b := zero_lt_one.trans_le hb
  let d := fun x : G => ((SimpleGraph.mulCayley (A:Set G)).dist 1 x : ℝ)
  have mem (x : G) {t : ℝ} (ht : 0 ≤ t) : d x ≤ t ↔ x ∈ ball A t := by
    simpa only [d, inv_one, one_mul] using dist_iff gen 1 x ht
  have lip (s x : G) (hs : s ∈ ball A 1) : d (s*x) ≤ 1 + d x :=
    (mem _ (by unfold d; positivity)).mpr (mem_ball_mul zero_le_one
      (by unfold d; positivity) hs ((mem _ (by unfold d; positivity)).mp le_rfl))
  let f (x : G) := max (R+b-d x) 0
  let B := ball A (R+2*b)
  let T := √((ball A R).card:ℝ)
  have tp : 0 < T := sqrt_pos.mpr (Vtlean.NonVN.card_pos A R)
  have t2 : T^2 = ((ball A R).card:ℝ) := sq_sqrt (by positivity)
  have out (x : G) (hx : x ∉ B) : R+2*b < d x :=
    lt_of_not_ge (mt (mem x (by positivity)).mp hx)
  have fn (x : G) (hx : x ∉ B) : f x = 0 := max_eq_right (by linarith [out x hx])
  have lower : b*T ≤ l2Norm f := by
    apply le_of_sq_le_sq _ (l2Norm_nonneg _)
    rw [mul_pow,t2,l2Norm_sq_real,mul_comm]
    calc
      _ = ∑ _ ∈ ball A R, b^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ ball A R, f x ^ 2 := sum_le_sum fun x hx =>
        pow_le_pow_left₀ bp.le (le_max_of_le_left (by linarith [(mem x hr).mpr hx])) _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  refine ⟨(2*T)⁻¹ • f,fun x => mul_nonneg (by positivity) (le_max_right ..),?_,?_,?_⟩
  · intro g hg
    simp only [Pi.smul_apply,smul_eq_mul,fn g hg,mul_zero]
  · rw [l2Norm_real_smul,abs_of_pos (by positivity : 0 < (2*T)⁻¹),
      le_inv_mul_iff₀ (by positivity)]
    linarith only [lower]
  intro g hg
  rw [displacement_smul,abs_of_pos (by positivity : 0 < (2*T)⁻¹),
    inv_mul_le_iff₀ (by positivity),mul_one]
  have g1 := subset_ball le_rfl hg
  have a (x : G) := lip g⁻¹ x (mem_ball_inv g1)
  have c (x : G) : d x ≤ 1 + d (g⁻¹*x) := by
    simpa only [mul_inv_cancel_left] using lip g (g⁻¹*x) g1
  have step (x : G) : |f (g⁻¹*x) - f x| ≤ 1 := by
    refine (abs_max_sub_max_le_abs _ _ _).trans (abs_le.mpr ?_)
    constructor <;> linarith only [a x,c x]
  apply le_of_sq_le_sq _ (by positivity)
  unfold displacement
  rw [l2Norm_sq_real,mul_pow,t2]
  calc
    _ = ∑ x ∈ B, (f (g⁻¹*x) - f x)^2 := by
      symm
      apply sum_subset (subset_univ _)
      intro x _ hx
      have z : f (g⁻¹*x) = 0 := max_eq_right (by linarith only [out x hx,c x,hb])
      simp only [fn x hx,z,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    _ ≤ ∑ _ ∈ B, (1:ℝ)^2 := sum_le_sum fun x _ =>
      sq_le_sq.mpr (by simpa only [abs_one] using step x)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,one_pow,mul_one]
      unfold B
      linarith only [dbl,Vtlean.NonVN.card_pos A R]

theorem Scales.cutoff (s : Scales) : Nonempty (Cutoff s.a.A s.P) := by
  have pp : 0 < (s.P:ℝ)^5 := pow_pos s.Pp _
  have b1 : 1 ≤ (s.P:ℝ)^3 := one_le_pow₀ s.P1
  have vol : volume s.a.A (exp (log ((s.P:ℝ)^5))) ≤ s.a.X := by
    apply le_trans _ s.a.card_le
    unfold volume
    rw [Nat.card_eq_fintype_card]
    exact log_le_log (Vtlean.NonVN.card_pos _ _) (Nat.cast_le.mpr (card_le_univ _))
  obtain ⟨R,hr,h,dbl⟩ := small_doubling vol (by linarith : 0 < 2*(s.P:ℝ)^3)
    (by rw [exp_log pp]; exact s.count_bound)
  obtain ⟨v,nn,supp,norm,move⟩ := cone s.a.good.generates (by linarith) hr dbl
  refine ⟨⟨v,nn,fun g hg => supp g (fun m => hg (ball_mono (h.trans s.count_bound) m)),?_,move⟩⟩
  linarith only [norm]

end BabaiDiameter.LogLog
