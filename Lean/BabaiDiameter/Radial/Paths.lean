import BabaiDiameter.Radial.Vectors
import BabaiDiameter.Smoothing.Action

/-! Independent samples, their product and the sum of predictable rotations. -/
set_option autoImplicit false
namespace BabaiDiameter.Radial
open Matrix
variable {α I G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {n : ℕ} (μ : Law α) (e : α → G)

abbrev Path (α : Type*) (n : ℕ) := Fin n → α

noncomputable def sample (μ : Law α) (n : ℕ) : Law (Path α n) := Law.pi (fun _ => μ)

def append (x : Path α n) (a : α) : Path α (n+1) := Fin.snoc x a

theorem ex_snoc (f : Path α (n+1) → ℝ) :
    (sample μ (n+1)).ex f = (sample μ n).ex fun x => μ.ex fun a => f (append x a) := by
  rw [sample,Law.pi_finSnoc]
  rfl

def endpoint : {n : ℕ} → Path α n → G
  | 0, _ => 1
  | n+1, x => endpoint (Fin.init x) * e (x (Fin.last n))

theorem endpoint_snoc (x : Path α n) (a : α) :
    endpoint e (append x a) = endpoint e x * e a := by
  simp only [endpoint,append,Fin.init_snoc,Fin.snoc_last]

theorem endpoint_law (μ : Law G) (n : ℕ) (f : G → ℝ) :
    ((sample μ n).ex fun x => f (endpoint id x)) = (steps μ n).ex f := by
  induction n generalizing f with
  | zero => simp only [endpoint,Law.ex_const,steps,Law.ex_pure]
  | succ n ih =>
    rw [ex_snoc,steps_succ_right,ex_convolve]
    simp only [endpoint_snoc,id_eq]
    exact ih (fun g => μ.ex fun y => f (g*y))

theorem endpoint_tail (V : BallSystem G) {L δ : ℝ} (lp : 0 ≤ L)
    [DecidableEq G] (tail : μ.pr (fun x => e x ∉ V.sets L) ≤ δ) (n : ℕ) :
    (sample μ n).pr (fun x => endpoint e x ∉ V.sets (n*L)) ≤ n*δ := by
  induction n with
  | zero =>
    simp only [Law.pr_eq,endpoint,Nat.cast_zero,zero_mul,not_true_eq_false,V.one le_rfl,
      ite_false,Law.ex_const,le_refl]
  | succ n ih =>
    rw [Law.pr_eq,ex_snoc,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    rw [Law.pr_eq] at ih tail
    refine le_trans ?_ (add_le_add ih tail)
    rw [← Law.ex_const (sample μ n) (μ.ex _),← Law.ex_add]
    apply Law.ex_mono
    intro x
    rw [← Law.ex_const μ (if endpoint e x ∉ V.sets (n*L) then (1:ℝ) else 0),← Law.ex_add]
    apply Law.ex_mono
    intro a
    rw [endpoint_snoc]
    split_ifs with h k t <;> norm_num1
    exfalso
    apply h
    apply V.mul (by positivity : (0:ℝ) ≤ n*L) lp <;> tauto

variable (U : UnitaryAction G I) (f g : α → I → ℂ)

noncomputable def mart : {n : ℕ} → Path α n → I → ℂ
  | 0, _ => 0
  | n+1, x => mart (Fin.init x) + U.rep (endpoint e (Fin.init x)) *ᵥ f (x (Fin.last n))

theorem mart_snoc (x : Path α n) (a : α) :
    mart e U f (append x a) = mart e U f x + U.rep (endpoint e x) *ᵥ f a := by
  simp only [mart,append,Fin.init_snoc,Fin.snoc_last]

theorem mart_sub (x : Path α n) :
    mart e U (fun a => f a - g a) x = mart e U f x - mart e U g x := by
  induction n with
  | zero => simp only [mart,sub_zero]
  | succ n ih =>
    simp only [mart,ih,mulVec_sub]
    abel

theorem mart_smul (c : ℝ) (x : Path α n) :
    mart e U (fun a => c • f a) x = c • mart e U f x := by
  induction n with
  | zero => simp only [mart,smul_zero]
  | succ n ih => simp only [mart,ih,mulVec_smul,smul_add]

theorem mart_bound {C : ℝ} (h : ∀ a, l2Norm (f a) ≤ C) (x : Path α n) :
    l2Norm (mart e U f x) ≤ n*C := by
  induction n with
  | zero => simp only [mart,l2Norm_zero,Nat.cast_zero,zero_mul,le_refl]
  | succ n ih =>
    rw [mart,Nat.cast_succ,add_mul,one_mul]
    apply le_trans (l2Norm_add_le _ _)
    rw [l2Norm_unitary_mulVec (U.unitary _)]
    exact add_le_add (ih _) (h _)

end BabaiDiameter.Radial
