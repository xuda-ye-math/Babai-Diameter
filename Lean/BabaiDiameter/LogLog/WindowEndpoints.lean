import BabaiDiameter.LogLog.WindowMoments
import BabaiDiameter.Segment.Net
import BabaiDiameter.Radial.Hitting

/-! Normalizing each compressed segment and applying the radial hitting estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Cut
open Matrix Real Radial
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m} (c : Cut s l)

noncomputable def sigma := √(Radial.energy c.law c.block)

theorem sigma_sq : c.sigma^2 = Radial.energy c.law c.block :=
  sq_sqrt (Radial.energy_nonneg _ _)

variable (tiny : selectionError k ≤ 1/10^20)
include tiny

theorem sigma_lower : 3/5*(l*s.value) ≤ c.sigma^2 := by rw [c.sigma_sq]; exact c.block_lower tiny

theorem sigma_pos : 0 < c.sigma := by
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  exact sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (c.block_lower tiny))

theorem normalized :
    Step c.law (fun x => c.sigma⁻¹ • c.block x) (r/16) (4*X) := by
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  have xp := h.reg.positive
  have sp := c.sigma_pos tiny
  have rp : 0 < (r:ℝ) := by exact_mod_cast (by linarith [h.rank_min] : 0 < r)
  refine Step.normalize sp c.block_zero c.sigma_sq.symm ?_ ?_
  · intro x
    apply (c.block_norm x).trans
    have t : √(l*s.value) ≤ 2*c.sigma := by
      rw [← sq_le_sq₀ (by positivity) (by positivity),sq_sqrt (by positivity)]
      linarith only [c.sigma_lower tiny,mul_pos lp vp]
    linarith only [mul_le_mul_of_nonneg_left t xp.le]
  · intro u
    apply (c.block_direction u).trans
    have le : 9*(l*s.value) ≤ 16*c.sigma^2 := by
      linarith only [c.sigma_lower tiny,mul_pos lp vp]
    apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right le rp.le)
      (sq_nonneg (l2Norm u)))
    exact le_of_eq (by field_simp)

include h in
omit tiny in
theorem scale_fit {M : ℕ} (hm : (M:ℝ) = X^10) :
    2^16 * ((r:ℝ)/16)^2 * (4*X)^2 ≤ (M:ℝ)/16 := by
  rw [hm]
  have xp := h.reg.positive
  have t : (65536:ℝ) ≤ X^4 :=
    le_trans (by linarith [h.reg.large])
      (le_self_pow₀ h.reg.xpos (by decide : 4 ≠ 0))
  have a := pow_le_pow_left₀ (Nat.cast_nonneg _) h.rank_max 2
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg X),
    mul_le_mul_of_nonneg_right t (show 0 ≤ X^6 by positivity)]

abbrev Trial (G : Type) (l : ℝ) (M : ℕ) := Radial.Path (Segment G l) M

noncomputable def experiment (M : ℕ) := sample c.law M

noncomputable def total {M : ℕ} (x : Trial G l M) := mart c.finish (regularAction G) c.block x

theorem concentration {M : ℕ} (hm : (M:ℝ) = X^10) (q : G → ℂ) :
    (c.experiment M).pr (fun x => l2Norm (c.total x - q) ≤ √((M:ℝ)*l*s.value)/100) ≤
      exp (-((r:ℝ)/1600)) := by
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  have sp := c.sigma_pos tiny
  have low : (100000:ℝ) ≤ r := by exact_mod_cast h.rank_min
  have hit := (c.normalized tiny).hitting (by linarith) (by linarith [h.reg.xpos])
    c.finish (regularAction G) (c.sigma⁻¹ • q) M (scale_fit (h:=h) hm)
    (by positivity : (0:ℝ) ≤ M/1600) le_rfl
  rw [show (r:ℝ)/16/100=(r:ℝ)/1600 by ring] at hit
  refine le_trans ((c.experiment M).pr_mono ?_) hit
  intro x hx
  rw [mart_smul,← smul_sub,l2Norm_real_smul,abs_of_pos (inv_pos.mpr sp),mul_pow,
    inv_pow,inv_mul_le_iff₀ (by positivity)]
  have sq := pow_le_pow_left₀ (l2Norm_nonneg _) hx 2
  rw [div_pow,sq_sqrt (by positivity)] at sq
  apply le_trans sq
  linarith only [mul_le_mul_of_nonneg_left (c.sigma_lower tiny) (Nat.cast_nonneg M),
    mul_nonneg (Nat.cast_nonneg M) (mul_pos lp vp).le]

end BabaiDiameter.LogLog.Window.Cut

/-! Comparing a concatenation of centered segments to the actual product. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Cut
open Matrix Real Radial
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m} (c : Cut s l)

noncomputable def product {M : ℕ} (x : Trial G l M) := Radial.endpoint c.finish x

noncomputable def actual {M : ℕ} (x : Trial G l M) := jump s.vector (c.product x)

noncomputable def untrimmed {M : ℕ} (x : Trial G l M) :=
  mart c.finish (regularAction G) c.full x

variable {M : ℕ}

theorem centered_error :
    Radial.energy (c.experiment M) (fun x => c.untrimmed x - c.total x) ≤
      4768*selectionError k*(M*l*s.value) := by
  have hz : mean c.law (fun x => c.full x - c.block x) = 0 := by
    rw [mean_sub,c.full_mean,c.block_zero,sub_zero]
  simp only [experiment,untrimmed,total,← mart_sub,mart_energy _ _ hz]
  exact (mul_le_mul_of_nonneg_left c.full_error (Nat.cast_nonneg M)).trans_eq (by ring)

theorem segment_drift (x : Segment G l) :
    l2Norm (jump s.vector (c.finish x) - c.full x) ≤ l*(√s.value / radiusScale k X ^ 700) := by
  have le := s.drift c.small
  rw [← complexVector_norm,← mean_jump] at le
  have eq : jump s.vector (c.finish x) = mart id (regularAction G) (jump s.vector) x :=
    (mart_jump id s.vector x).symm
  rw [eq,full,← mart_sub]
  simp only [Run.Selected.uncut,centered,sub_sub_cancel]
  exact (mart_bound _ _ _ (fun _ => le) _).trans
    (mul_le_mul_of_nonneg_right c.floor_bounds.2 (by
      have := h.radius_exceeds
      positivity))

theorem product_drift (x : Trial G l M) :
    l2Norm (c.actual x - c.untrimmed x) ≤ (M*l)*(√s.value / radiusScale k X ^ 700) := by
  rw [actual,product,← mart_jump,untrimmed,← mart_sub,mul_assoc]
  exact mart_bound _ _ _ c.segment_drift _

include c in
theorem many_steps (hm : (M:ℝ) = X^10) {n : ℕ} (hn : 32 ≤ n) :
    M*l / (radiusScale k X)^n ≤ selectionError k := by
  have qp := h.radius_exceeds
  have reg := h.reg
  have ml : (M:ℝ)*l ≤ radiusScale k X ^ 31 := by
    rw [hm,pow_succ _ 30,mul_comm (_^30)]
    exact mul_le_mul (reg.dominates_fixed (m:=10) (by norm_num)) c.upper (by linarith [c.two])
      (zero_lt_one.trans qp).le
  refine le_trans ?_ reg.inverse_le_error
  rw [div_le_div_iff₀ (by positivity) reg.positive,one_mul]
  apply le_trans (b:=radiusScale k X ^ 32) _ (pow_le_pow_right₀ qp.le hn)
  rw [pow_succ]
  apply mul_le_mul ml _ reg.positive.le (by positivity)
  simpa only [pow_one] using reg.dominates_fixed (m:=1) (by norm_num)

theorem drift_energy (hm : (M:ℝ) = X^10) :
    Radial.energy (c.experiment M) (fun x => c.actual x - c.untrimmed x) ≤
      selectionError k * (M*l*s.value) := by
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  apply (c.experiment M).ex_le_const
  intro x
  apply le_trans (pow_le_pow_left₀ (l2Norm_nonneg _) (c.product_drift x) 2)
  rw [mul_pow,div_pow,sq_sqrt vp.le,← pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (c.many_steps hm (n:=700*2) (by decide))
    (by positivity))
  exact le_of_eq (by ring)

theorem actual_error (hm : (M:ℝ) = X^10) :
    Radial.energy (c.experiment M) (fun x => c.actual x - c.total x) ≤
      9538*selectionError k*(M*l*s.value) := by
  exact (energy_diff _ _ c.untrimmed _).trans (by
    linarith only [c.drift_energy hm,c.centered_error (M:=M)])

theorem total_energy (M : ℕ) :
    Radial.energy (c.experiment M) c.total ≤ M*l*s.value := by
  unfold experiment total
  rw [mart_energy _ _ c.block_zero,mul_assoc]
  exact mul_le_mul_of_nonneg_left c.block_upper (Nat.cast_nonneg _)

end BabaiDiameter.LogLog.Window.Cut

/-! A simultaneous good event for word length, displacement and approximation. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Cut
open Matrix Real Radial
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m} (c : Cut s l)
open Vtlean.NonVN
variable {M : ℕ}

theorem length_error (hm : (M:ℝ) = X^10) :
    (c.experiment M).pr (fun x => c.product x ∉ ball A (M*l*radiusScale k X^205)) ≤
      selectionError k := by
  have qp := h.radius_exceeds
  have t := endpoint_tail s.stepLaw id (wordBalls A)
    (L:=radiusScale k X ^ 205) (by positivity)
    (δ:=1/radiusScale k X ^ 1000) s.step_length ⌊l⌋₊
  have u := endpoint_tail c.law c.finish (wordBalls A)
    (L:=(⌊l⌋₊:ℝ) * radiusScale k X ^ 205) (by positivity) t M
  refine le_trans (le_trans ((c.experiment M).pr_mono ?_) u) ?_
  · intro x hx hmem
    apply hx
    apply (wordBalls A).mono _ hmem
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.floor_bounds.2
      (Nat.cast_nonneg M)) (by positivity)
  · rw [← mul_assoc,← mul_div_assoc,mul_one]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left c.floor_bounds.2 (Nat.cast_nonneg M))
      (by positivity)).trans (c.many_steps hm (by decide))

theorem norm_event {α I : Type*} [Fintype I] (μ : Law α) (f : α → I → ℂ)
    {t : ℝ} (tp : 0 < t) (le : Radial.energy μ f ≤ t^2 / 8) :
    7/8 ≤ μ.pr (fun x => l2Norm (f x) ≤ t) := by
  have up := event_lower μ (fun x => ¬ l2Norm (f x) ≤ t) (F:=fun x => l2Norm (f x)^2)
    (c:=t^2) (fun x => sq_nonneg _) (fun _ hx => pow_le_pow_left₀ tp.le (le_of_not_ge hx) 2)
  rw [Law.pr_not] at up
  apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
  unfold Radial.energy at le
  linarith only [le,up]

noncomputable def radius (M : ℕ) (_c : Cut s l) := √((M:ℝ)*l*s.value)

theorem radius_pos (hm : (M:ℝ)=X^10) : 0 < c.radius M := by
  have xp := h.reg.positive
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  rw [radius,hm]
  positivity

theorem radius_sq (M : ℕ) : (c.radius M)^2 = M*l*s.value := by
  have lp := zero_lt_one.trans c.large
  have vp := s.value_positive c.small
  exact sq_sqrt (by positivity)

def good {M : ℕ} (x : Trial G l M) : Prop :=
  c.product x ∈ ball A (M*l*radiusScale k X^205) ∧
  l2Norm (c.total x) ≤ 10*c.radius M ∧
  l2Norm (c.actual x - c.total x) ≤ c.radius M / 1000

theorem good_mass (tiny : selectionError k ≤ 1/10^20) (hm : (M:ℝ)=X^10) :
    1/2 ≤ (c.experiment M).pr c.good := by
  have tp := c.radius_pos hm
  have le := c.length_error hm
  rw [Law.pr_not] at le
  have short : 7/8 ≤ (c.experiment M).pr
      (fun x => c.product x ∈ ball A (M*l*radiusScale k X^205)) := by linarith only [le,tiny]
  have b : 7/8 ≤ (c.experiment M).pr (fun x => l2Norm (c.total x) ≤ 10*c.radius M) := by
    apply norm_event _ c.total (by positivity)
    rw [mul_pow,c.radius_sq]
    linarith only [c.total_energy M,Radial.energy_nonneg (c.experiment M) c.total]
  have d : 7/8 ≤ (c.experiment M).pr
      (fun x => l2Norm (c.actual x - c.total x) ≤ c.radius M / 1000) := by
    apply norm_event _ (fun x => c.actual x - c.total x) (by positivity)
    rw [div_pow,c.radius_sq]
    have nn : 0 ≤ M*l*s.value := by rw [← c.radius_sq]; positivity
    linarith only [c.actual_error hm,mul_le_mul_of_nonneg_right tiny nn,nn]
  apply le_trans _ ((c.experiment M).le_pr_and _ _)
  have both := (c.experiment M).le_pr_and (fun x => l2Norm (c.total x) ≤ 10*c.radius M)
    (fun x => l2Norm (c.actual x - c.total x) ≤ c.radius M / 1000)
  linarith only [short,b,d,both]

end BabaiDiameter.LogLog.Window.Cut

/-! Packing actual endpoints and ruling out failure of the model window. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Cut
open Matrix Real Radial
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m} (c : Cut s l)
open Vtlean.NonVN Finset
variable {M : ℕ}

theorem good_displacement (hm : (M:ℝ)=X^10) {x : Trial G l M} (hx : c.good x) :
    c.product x ∈ dispBall s.vector (100*c.radius M) := by
  rw [mem_dispBall,← jump_norm]
  change l2Norm (c.actual x) ≤ _
  have h1 := l2Norm_add_le (c.actual x-c.total x) (c.total x)
  rw [sub_add_cancel] at h1
  linarith only [c.radius_pos hm,hx.2.1,hx.2.2,h1]

theorem good_cover (hm : (M:ℝ)=X^10) {x : Trial G l M} (hx : c.good x)
    {y : G} (hy : (c.product x)⁻¹*y ∈ dispBall s.vector (c.radius M/2000)) :
    l2Norm (c.total x - jump s.vector y) ≤ c.radius M/100 := by
  have a := mem_dispBall.mp hy
  rw [← jump_distance] at a
  refine (Radial.triangle _ (c.actual x) _).trans ?_
  rw [l2Norm_sub_comm (c.total x)]
  change l2Norm (c.actual x - jump s.vector y) ≤ _ at a
  linarith only [a,hx.2.2,c.radius_pos hm]

theorem separated_endpoints (tiny : selectionError k ≤ 1/10^20)
    (hm : (M:ℝ)=X^10) :
    ∃ D : Finset G, D.Nonempty ∧ (r:ℝ)/2000 ≤ log (D.card:ℝ) ∧
      D ⊆ ball A (M*l*radiusScale k X^205) ∧
      D ⊆ dispBall s.vector (100*c.radius M) ∧
      ∀ x ∈ D, ∀ y ∈ D, x ≠ y → x⁻¹*y ∉ dispBall s.vector (c.radius M/2000) := by
  let P := ball A (M*l*radiusScale k X^205) ∩ dispBall s.vector (100*c.radius M)
  let E := fun y : G => fun x : Trial G l M =>
    l2Norm (c.total x - jump s.vector y) ≤ c.radius M/100
  obtain ⟨D,sub,sep,cover⟩ := (displacementBalls s.vector).net P
    (div_nonneg (c.radius_pos hm).le (by norm_num : (0:ℝ) ≤ 2000))
  have mass : (1:ℝ)/2 ≤ D.card * exp (-((r:ℝ)/1600)) := by
    refine (c.good_mass tiny hm).trans (le_trans ((c.experiment M).pr_mono ?_)
      ((c.experiment M).pr_exists_mem_le_card_mul D (E:=E)
        (fun y _ => c.concentration tiny hm (jump s.vector y))))
    intro x hx
    obtain ⟨y,hy,near⟩ := cover _ (mem_inter.mpr ⟨hx.1,c.good_displacement hm hx⟩)
    exact ⟨y,hy,c.good_cover hm hx near⟩
  obtain ⟨ne,sz⟩ := net_size h.rank_min mass
  exact ⟨D,ne,sz,fun _ hd => (mem_inter.mp (sub hd)).1,
    fun _ hd => (mem_inter.mp (sub hd)).2,sep⟩

end BabaiDiameter.LogLog.Window.Cut

namespace BabaiDiameter.LogLog.Window
open Real Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}

theorem Run.Selected.many {h : Run k X S v R A r}
    (s : h.Selected i j m) (tiny : selectionError k ≤ 1/10^20) :
    ManyEndpoints A (displacementBalls s.vector) X (radiusScale k X) s.value r := by
  intro l lo hi
  let c : Cut s l := ⟨lo,hi,by linarith only [tiny]⟩
  obtain ⟨N,hn⟩ := h.integral
  have hm : ((N^10:ℕ):ℝ)=X^10 := by rw [Nat.cast_pow,hn]
  have d := c.separated_endpoints tiny hm
  unfold Cut.radius at d
  rw [hm] at d
  exact d

theorem Run.impossible (h : Run k X S v R A r)
    (tiny : selectionError k ≤ 1/10^20) : False := by
  obtain ⟨i,j,m,s⟩ := h.selection
  exact h.no_endpoints _ _ (s.value_positive (by linarith only [tiny])) (s.many tiny)

end BabaiDiameter.LogLog.Window
