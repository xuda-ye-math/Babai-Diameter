import BabaiDiameter.Basic
import Shared.LinearAlgebra.VectorNorm

set_option autoImplicit false

/-! Counting measure, the left regular representation and the diameter comparison. -/

namespace BabaiDiameter
open Matrix Finset Real Vtlean.NonVN
universe u
variable {G : Type u} [Group G] [Fintype G]

noncomputable def displacement (f : G → ℝ) (g : G) : ℝ :=
  l2Norm (fun x => f (g⁻¹ * x) - f x)

theorem displacement_inv (f : G → ℝ) (g : G) :
    displacement f g⁻¹ = displacement f g := by
  unfold displacement
  rw [← l2Norm_comp_equiv (fun x => f ((g⁻¹)⁻¹ * x) - f x) (Equiv.mulLeft g⁻¹)]
  simp only [Function.comp_def, show ∀ x, Equiv.mulLeft g⁻¹ x = g⁻¹ * x from fun _ => rfl, inv_inv, mul_inv_cancel_left]
  exact l2Norm_sub_comm f (fun x => f (g⁻¹ * x))

theorem displacement_mul (f : G → ℝ) (g h : G) :
    displacement f (g * h) ≤ displacement f g + displacement f h := by
  let v := fun x => f (h⁻¹ * x) - f x
  let w := fun x => f (g⁻¹ * x) - f x
  have eq : (fun x => f ((g * h)⁻¹ * x) - f x) = w + v ∘ Equiv.mulLeft g⁻¹ := by
    funext x
    simp only [Pi.add_apply, Function.comp_apply, show ∀ x, Equiv.mulLeft g⁻¹ x = g⁻¹ * x from fun _ => rfl, v, w, _root_.mul_inv_rev, _root_.mul_assoc]
    ring
  unfold displacement
  rw [eq]
  exact (l2Norm_add_le _ _).trans_eq (congrArg (l2Norm w + ·) (l2Norm_comp_equiv v _))

theorem displacement_word {S : Set G} {f : G → ℝ} {r : ℝ}
    (step : ∀ s ∈ S, displacement f s ≤ r) (w : List G) (hw : ∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) :
    displacement f w.prod ≤ (w.length : ℝ) * r := by
  induction w with
  | nil => simp [displacement, l2Norm_def]
  | cons s w ih =>
    rw [List.forall_mem_cons] at hw
    have hs : displacement f s ≤ r := by
      rcases hw.1 with h|h
      · exact step _ h
      simpa only [displacement_inv] using step _ h
    rw [List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (displacement_mul f _ _).trans (add_le_add hs (ih hw.2))

theorem sum_displacement_sq {f : G → ℝ} (zero : ∑ x, f x = 0) :
    ∑ g, displacement f g ^ 2 = (Fintype.card G : ℝ) * (2 * l2Norm f ^ 2) := by
  simp only [displacement, l2Norm_sq_real]
  rw [sum_comm]
  have row (x : G) : ∑ g, (f (g⁻¹ * x) - f x)^2 =
      (∑ y, f y ^ 2) + Fintype.card G * f x ^ 2 := by
    rw [show (∑ g, (f (g⁻¹ * x) - f x)^2) = ∑ y, (f y - f x)^2 from
      ((Equiv.inv G).trans (Equiv.mulRight x)).sum_comp (fun y => (f y - f x)^2)]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      zero, mul_zero, zero_mul, sub_zero, sum_const, card_univ, nsmul_eq_mul]
  simp only [row, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

/-- On the mean-zero subspace, moving each generator by at most r
forces the word diameter times r to dominate the norm times sqrt 2. -/
theorem lower_comparison {S : Set G} (f : G → ℝ) (zero : ∑ x, f x = 0)
    {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (step : ∀ s ∈ S, displacement f s ≤ r)
    (cover : WordBound S R) : √2 * l2Norm f ≤ R * r := by
  have point (g : G) : displacement f g ^ 2 ≤ (R * r)^2 := by
    obtain ⟨w, hw, len, rfl⟩ := cover g
    exact pow_le_pow_left₀ (l2Norm_nonneg _)
      ((displacement_word step w hw).trans (mul_le_mul_of_nonneg_right len hr)) 2
  have b := sum_le_sum (s := univ) (fun g _ => point g)
  rw [sum_displacement_sq zero, sum_const, card_univ, nsmul_eq_mul] at b
  apply le_of_sq_le_sq _ (mul_nonneg hR hr)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card G)).mp b

open Vtlean.FiniteSimple

/-- Subtract a right translate. This centers f and preserves all left displacement estimates
up to a factor of two, without an estimate for its mean. -/
private theorem center_by_translate (f : G → ℝ) (z : G) :
    let v := fun x => f x - f (x * z)
    (∑ x, v x) = 0 ∧ ∀ g, displacement v g ≤ 2 * displacement f g := by
  dsimp only
  constructor
  · rw [sum_sub_distrib, show (∑ x, f (x * z)) = ∑ x, f x from Equiv.sum_comp (Equiv.mulRight z) f, sub_self]
  intro g
  let d := fun x => f (g⁻¹ * x) - f x
  have eq : (fun x => f (g⁻¹*x) - f (g⁻¹*x*z) - (f x - f (x*z))) = d + -(d ∘ Equiv.mulRight z) := by
    funext x
    change _ = f (g⁻¹*x) - f x + -(f (g⁻¹*(x*z)) - f (x*z))
    rw [_root_.mul_assoc]
    ring
  unfold displacement
  rw [eq, two_mul]
  apply (l2Norm_add_le _ _).trans
  rw [l2Norm_neg, l2Norm_comp_equiv]

private theorem supported_step (f : G → ℝ) (B : Finset G) (s : G)
    (supp : ∀ x, x ∉ B → f x = 0)
    (step : ∀ x, |f (s⁻¹ * x) - f x| ≤ 1) :
    displacement f s ^ 2 ≤ 2 * (B.card : ℝ) := by
  classical
  let I := fun x => if x ∈ B then (1 : ℝ) else 0
  have sumI : ∑ x, I x = (B.card : ℝ) := by
    simp only [I, Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have point (x : G) : (f (s⁻¹ * x) - f x)^2 ≤ I (s⁻¹ * x) + I x := by
    have u : (f (s⁻¹ * x) - f x)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (step x) 2
    by_cases h : s⁻¹ * x ∈ B
    · apply u.trans
      simp only [I, ite_eq_left h]
      split <;> norm_num
    by_cases k : x ∈ B
    · simpa [I, h, k] using u
    simp [supp _ h, supp _ k, I, h, k]
  unfold displacement
  rw [l2Norm_sq_real]
  apply (sum_le_sum (s := univ) (fun x _ => point x)).trans_eq
  rw [sum_add_distrib, show (∑ x, I (s⁻¹ * x)) = ∑ x, I x from Equiv.sum_comp (Equiv.mulLeft s⁻¹) I,
    sumI, two_mul]

variable [Nontrivial G] {S : Finset G}

private theorem cone_trial (gen : Subgroup.closure (S : Set G) = ⊤)
    {R b : ℝ} (hr : 0 ≤ R) (hb : 0 < b)
    (room : 2 * (R + b) < ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ))
    (dbl : ((ball S (R+b)).card : ℝ) ≤ 2 * ((ball S R).card : ℝ)) :
    ∃ v : G → ℝ, (∑ x, v x) = 0 ∧
      b * √((ball S R).card : ℝ) ≤ l2Norm v ∧
      ∀ s ∈ S, displacement v s ≤ 4 * √((ball S R).card : ℝ) := by
  let d := fun x : G => ((SimpleGraph.mulCayley (S : Set G)).dist 1 x : ℝ)
  have mem (x : G) {t : ℝ} (ht : 0 ≤ t) : d x ≤ t ↔ x ∈ ball S t := by
    simpa only [d, inv_one, one_mul] using dist_iff gen 1 x ht
  have lip (s x : G) (hs : s ∈ ball S 1) : d (s*x) ≤ 1 + d x :=
    (mem _ (by unfold d; positivity)).mpr (mem_ball_mul zero_le_one
      (by unfold d; positivity) hs ((mem _ (by unfold d; positivity)).mp le_rfl))
  have far : ¬ ∀ x, x ∈ ball S (2 * (R+b)) :=
    fun h => room.not_ge ((diam_le_iff gen (by positivity)).mpr h)
  obtain ⟨z, hz⟩ := not_forall.mp far
  let f := fun x => max 0 (R + b - d x)
  have supp (x) (hx : x ∉ ball S (R+b)) : f x = 0 :=
    max_eq_left (sub_nonpos.mpr (lt_of_not_ge (mt (mem x (by positivity)).mp hx)).le)
  let v := fun x => f x - f (x*z)
  obtain ⟨zero, shift⟩ := center_by_translate f z
  refine ⟨v, zero, ?_, ?_⟩
  · have base (x) (hx : x ∈ ball S R) : b ≤ v x := by
      have out : x*z ∉ ball S (R+b) := by
        intro h
        have m := mem_ball_mul hr (by positivity) (mem_ball_inv hx) h
        rw [inv_mul_cancel_left] at m
        exact hz (ball_mono (by linarith) m)
      dsimp only [v]
      rw [supp _ out, sub_zero]
      exact le_max_of_le_right (by linarith [(mem x hr).mpr hx])
    apply le_of_sq_le_sq _ (l2Norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm, l2Norm_sq_real]
    calc
      _ = ∑ _x ∈ ball S R, b^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ ball S R, v x^2 := sum_le_sum fun x hx => pow_le_pow_left₀ hb.le (base x hx) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  · intro s hs
    have sm : s ∈ ball S 1 := subset_ball le_rfl hs
    have step (x : G) : |f (s⁻¹ * x) - f x| ≤ 1 := by
      have a := lip s⁻¹ x (mem_ball_inv sm)
      have c := lip s (s⁻¹ * x) sm
      rw [mul_inv_cancel_left] at c
      unfold f
      rw [abs_le]
      constructor
      · have h := le_max_right (0 : ℝ) (R+b-d (s⁻¹*x))
        have hn := le_max_left (0 : ℝ) (R+b-d (s⁻¹*x))
        rcases max_choice (0 : ℝ) (R+b-d x) with e | e <;> linarith
      · have h := le_max_right (0 : ℝ) (R+b-d x)
        have hn := le_max_left (0 : ℝ) (R+b-d x)
        rcases max_choice (0 : ℝ) (R+b-d (s⁻¹*x)) with e | e <;> linarith
    apply (shift s).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linarith [supported_step f _ s supp step]

/-- A direct test vector for the upper comparison, with real radii. -/
theorem upper_comparison (gen : Subgroup.closure (S : Set G) = ⊤)
    {X : ℝ} (hx : 1 ≤ X) (size : log (Nat.card G : ℝ) ≤ X) :
    ∃ v : G → ℝ, (∑ x, v x) = 0 ∧ l2Norm v = 1 ∧
      ∀ s ∈ S, ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) * displacement v s ≤ 64 * X := by
  let D := ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ)
  have dp : 0 < D := Nat.cast_pos.mpr (diam_pos gen)
  have xp : 0 < X := by linarith
  let b := D / (16 * X)
  have bp : 0 < b := div_pos dp (by positivity)
  have eq : 16 * X * b = D := mul_div_cancel₀ D (by positivity)
  have len : countStep X * (2 * (b / 2)) ≤ D / 4 := by
    have bound : (countStep X : ℝ) ≤ 4 * X := by linarith [countStep_le xp.le]
    linarith [mul_le_mul_of_nonneg_right bound bp.le]
  have vol : volume S (exp (log D)) ≤ X := by
    apply le_trans _ size
    unfold volume
    rw [Nat.card_eq_fintype_card]
    exact log_le_log (Vtlean.NonVN.card_pos _ _) (Nat.cast_le.mpr (card_le_univ _))
  obtain ⟨R, hr, room, dbl⟩ := small_doubling vol (show 0 < b/2 by positivity)
    (len.trans (by rw [exp_log dp]; linarith))
  rw [show 2 * (b/2) = b by ring] at dbl room len
  have narrow : 2 * (R + b) < D := by linarith
  obtain ⟨v, zero, lower, upper⟩ := cone_trial gen hr bp narrow dbl
  have cpos := Vtlean.NonVN.card_pos S R
  have vp : 0 < l2Norm v := lt_of_lt_of_le (mul_pos bp (sqrt_pos.mpr cpos)) lower
  refine ⟨(l2Norm v)⁻¹ • v, ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, zero, mul_zero]
  · rw [l2Norm_real_smul, abs_of_pos (inv_pos.mpr vp), inv_mul_cancel₀ vp.ne']
  intro s hs
  have sc : displacement ((l2Norm v)⁻¹ • v) s = (l2Norm v)⁻¹ * displacement v s := by
    unfold displacement
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    exact (l2Norm_real_smul (l2Norm v)⁻¹ (fun x => v (s⁻¹*x) - v x)).trans
      (by rw [abs_of_pos (inv_pos.mpr vp)])
  rw [sc, mul_left_comm, inv_mul_le_iff₀ vp]
  change D * displacement v s ≤ _
  apply (mul_le_mul_of_nonneg_left (upper s hs) dp.le).trans
  rw [← eq]
  linarith only [mul_le_mul_of_nonneg_left lower xp.le]

/-- Unit vectors orthogonal to the constants in the real regular representation. -/
def testSphere (G : Type u) [Fintype G] : Set (G → ℝ) :=
  {v | (∑ x, v x) = 0 ∧ l2Norm v = 1}

noncomputable def regularGap (S : Finset G) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ testSphere G, ∀ s ∈ S, displacement v s ≤ r}

noncomputable def inverseGap (S : Finset G) : ℝ := (regularGap S)⁻¹

omit [Nontrivial G] [Group G] in
private theorem testSphere_compact : IsCompact (testSphere G) := by
  apply (isCompact_closedBall (0 : G → ℝ) 1).of_isClosed_subset
  · unfold testSphere
    rw [Set.ofPred_and]
    refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) (isClosed_eq ?_ continuous_const)
    change Continuous (fun v : G → ℝ => l2Norm v)
    simp_rw [l2Norm_def]
    fun_prop
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (norm_apply_le_l2Norm v i).trans_eq hv.2

theorem gap_minimum (gen : Subgroup.closure (S : Set G) = ⊤) :
    IsLeast {r : ℝ | ∃ v ∈ testSphere G, ∀ s ∈ S, displacement v s ≤ r} (regularGap S) := by
  have ne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, coe_empty, Subgroup.closure_empty] at gen
    exact bot_ne_top gen
  obtain ⟨v, hz, hn, _⟩ := upper_comparison gen
    (le_max_left 1 (log (Nat.card G : ℝ))) (le_max_right _ _)
  let gap := fun v => S.sup' ne (displacement v)
  have ct : Continuous gap := by
    apply Continuous.finset_sup'_apply (f := fun s v => displacement v s) ne
    intro s _
    simp only [displacement, l2Norm_def]
    fun_prop
  obtain ⟨w, hw, least⟩ := testSphere_compact.exists_isMinOn
    (show (testSphere G).Nonempty from ⟨v, hz, hn⟩) ct.continuousOn
  have first : IsLeast {r : ℝ | ∃ v ∈ testSphere G, ∀ s ∈ S, displacement v s ≤ r} (gap w) := by
    refine ⟨⟨w, hw, fun _ hs => le_sup' _ hs⟩, ?_⟩
    rintro r ⟨f, hf, bound⟩
    exact (least hf).trans (sup'_le ne _ bound)
  unfold regularGap
  rw [first.csInf_eq]
  exact first

theorem comparison (gen : Subgroup.closure (S : Set G) = ⊤)
    {X : ℝ} (hx : 1 ≤ X) (size : log (Nat.card G : ℝ) ≤ X) :
    let D := ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ)
    0 < regularGap S ∧ √2 * inverseGap S ≤ D ∧ D ≤ 64 * X * inverseGap S := by
  let D := ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ)
  have dp : 0 < D := Nat.cast_pos.mpr (diam_pos gen)
  have least := gap_minimum gen
  obtain ⟨w, hw, steps⟩ := least.1
  have nn : 0 ≤ regularGap S := by
    by_contra! neg
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun s hs =>
      neg.not_ge ((l2Norm_nonneg _).trans (steps s hs))
    rw [e, coe_empty, Subgroup.closure_empty] at gen
    exact bot_ne_top gen
  have cov : WordBound (S : Set G) D := (diam_le_iff_words gen dp.le).mp le_rfl
  have left := lower_comparison w hw.1 nn dp.le steps cov
  rw [hw.2, mul_one] at left
  have gp : 0 < regularGap S := by
    apply nn.lt_of_ne
    intro eq
    rw [← eq, mul_zero] at left
    exact (by positivity : 0 < √(2:ℝ)).not_ge left
  refine ⟨gp, (mul_inv_le_iff₀ gp).mpr left, (le_mul_inv_iff₀ gp).mpr ?_⟩
  obtain ⟨v, zero, unit, step⟩ := upper_comparison gen hx size
  rw [mul_comm D, ← le_div_iff₀ dp]
  exact least.2 ⟨v, ⟨zero, unit⟩, fun s hs =>
    (le_div_iff₀ dp).mpr (by rw [mul_comm]; exact step s hs)⟩

omit [Fintype G] [Nontrivial G] in
structure Admissible (A : Finset G) : Prop where
  unit : 1 ∈ A
  inv : ∀ a ∈ A, a⁻¹ ∈ A
  generates : Subgroup.closure (A : Set G) = ⊤

noncomputable def budget (F L : ℝ) (A : Finset G) : ℝ :=
  F + L * log (log (Nat.card G : ℝ) / log (A.card : ℝ))

omit [Fintype G] in
theorem Admissible.positive (h : Admissible S) : 0 < log (S.card : ℝ) := by
  have some : ∃ x ∈ S, x ≠ 1 := by
    by_contra! only
    have le : Subgroup.closure (S : Set G) ≤ ⊥ :=
      (Subgroup.closure_le _).mpr fun x hx => Subgroup.mem_bot.mpr (only x hx)
    exact top_ne_bot (top_unique (h.generates ▸ le : (⊤ : Subgroup G) ≤ ⊥)).symm
  obtain ⟨x, hx, ne⟩ := some
  exact log_pos (by exact_mod_cast (Finset.one_lt_card.mpr ⟨x, hx, 1, h.unit, ne⟩))

/-- Minimize the reciprocal of the quantity maximized in the paper. -/
def Extremal (F L : ℝ) (A : Finset G) : Prop :=
  Admissible A ∧ ∀ T : Finset G, Admissible T →
    regularGap A * exp (budget F L A) ≤ regularGap T * exp (budget F L T)

omit [Nontrivial G] in
theorem exists_extremal (F L : ℝ) : ∃ A : Finset G, Extremal F L A := by
  classical
  let U := univ.filter (fun T : Finset G => Admissible T)
  have full : Admissible (univ : Finset G) :=
    ⟨mem_univ _, fun _ _ => mem_univ _, by rw [coe_univ, Subgroup.closure_univ]⟩
  obtain ⟨A, hA, min⟩ := U.exists_min_image (fun T => regularGap T * exp (budget F L T))
    ⟨univ, mem_filter.mpr ⟨mem_univ _, full⟩⟩
  exact ⟨A, (mem_filter.mp hA).2, fun T ht => min T (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩

noncomputable def dispBall (v : G → ℝ) (s : ℝ) : Finset G := by
  classical exact univ.filter fun g => displacement v g ≤ s

omit [Nontrivial G] in
theorem mem_dispBall {v : G → ℝ} {s : ℝ} {g : G} : g ∈ dispBall v s ↔ displacement v g ≤ s := by
  classical simp [dispBall]

omit [Nontrivial G] in
theorem displacement_smul (v : G → ℝ) (a : ℝ) (g : G) :
    displacement (a • v) g = |a| * displacement v g := by
  unfold displacement
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
  exact l2Norm_real_smul a (fun x => v (g⁻¹*x) - v x)

private theorem log_budget_bound {A T : Finset G} {F L s : ℝ} (ha : Admissible A)
    (ht : Admissible T) (hs : 0 < s) (hl : 0 < L)
    (cost : exp (budget F L A) ≤ s * exp (budget F L T)) :
    log (T.card : ℝ) ≤ log (A.card : ℝ) * s ^ (1 / L) := by
  have bp := log_pos (by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card : (1:ℝ) < Nat.card G)
  have a := ha.positive
  have t := ht.positive
  have p := log_le_log (exp_pos _) cost
  rw [log_exp, log_mul hs.ne' (exp_pos _).ne', log_exp] at p
  unfold budget at p
  rw [log_div bp.ne' a.ne', log_div bp.ne' t.ne'] at p
  rw [← log_le_log_iff t (mul_pos a (rpow_pos_of_pos hs _)), log_mul a.ne'
    (rpow_pos_of_pos hs _).ne', log_rpow hs]
  apply (mul_le_mul_iff_right₀ hl).mp
  rw [mul_add, ← _root_.mul_assoc L (1 / L), one_div, mul_inv_cancel₀ hl.ne', one_mul]
  linarith

/-- A single mean-zero vector and its displacement balls simultaneously at all radii. -/
theorem extremal_growth {F L : ℝ} (hl : 0 < L) (best : Extremal F L S) :
    ∃ v : G → ℝ, (∑ x, v x) = 0 ∧ l2Norm v = inverseGap S ∧ S = dispBall v 1 ∧
      ∀ s : ℝ, 1 ≤ s → log ((dispBall v s).card : ℝ) ≤ log (S.card : ℝ) * s ^ (1/L) := by
  have ha := best.1
  have gp := (comparison ha.generates (le_max_left 1 (log (Nat.card G : ℝ)))
    (le_max_right _ _)).1
  obtain ⟨w, hw, step⟩ := (gap_minimum ha.generates).1
  let v := (regularGap S)⁻¹ • w
  have bound (g : G) : displacement v g = (regularGap S)⁻¹ * displacement w g := by
    dsimp only [v]
    rw [displacement_smul, abs_of_pos (inv_pos.mpr gp)]
  have inc (s : ℝ) (hs : 1 ≤ s) : S ⊆ dispBall v s := by
    intro x hx
    rw [mem_dispBall, bound]
    exact ((inv_mul_le_iff₀ gp).mpr (by rw [mul_one]; exact step x hx) :
      (regularGap S)⁻¹ * displacement w x ≤ 1).trans hs
  have growth (s : ℝ) (hs : 1 ≤ s) :
      log ((dispBall v s).card : ℝ) ≤ log (S.card : ℝ) * s ^ (1/L) := by
    let T := dispBall v s
    have ht : Admissible T := by
      refine ⟨inc s hs ha.unit, ?_, top_unique ?_⟩
      · intro x hx
        rw [mem_dispBall, displacement_inv]
        exact mem_dispBall.mp hx
      rw [← ha.generates]
      exact Subgroup.closure_mono (show (S : Set G) ⊆ (T : Set G) from inc s hs)
    have test : regularGap T ≤ regularGap S * s := by
      refine (gap_minimum ht.generates).2 ⟨w, hw, ?_⟩
      intro x hx
      exact (inv_mul_le_iff₀ gp).mp ((bound x).symm.trans_le (mem_dispBall.mp hx))
    apply log_budget_bound (F := F) ha ht (by linarith) hl
    apply (mul_le_mul_iff_right₀ gp).mp
    rw [← _root_.mul_assoc]
    exact (best.2 T ht).trans (mul_le_mul_of_nonneg_right test (exp_pos _).le)
  refine ⟨v, ?_, ?_, ?_, growth⟩
  · simp only [v, Pi.smul_apply, smul_eq_mul, ← mul_sum, hw.1, mul_zero]
  · dsimp only [v]
    rw [l2Norm_real_smul, abs_of_pos (inv_pos.mpr gp), hw.2, mul_one]
    rfl
  · have h := growth 1 le_rfl
    rw [Real.one_rpow, mul_one] at h
    have sn := Finset.card_pos.mpr (show S.Nonempty from ⟨1, ha.unit⟩)
    have tn := sn.trans_le (Finset.card_le_card (inc 1 le_rfl))
    exact eq_of_subset_of_card_le (inc 1 le_rfl) (Nat.cast_le.mp
      ((log_le_log_iff (Nat.cast_pos.mpr tn) (Nat.cast_pos.mpr sn)).mp h))

end BabaiDiameter
