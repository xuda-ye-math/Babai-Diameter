import BabaiDiameter.LogLog.ScreenDensity

/-! Removing the observation in a larger ball using its actual volume
and the multiplicities of the conjugation map. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Screen
open Real Matrix HS Moments
open scoped ComplexOrder MatrixOrder

open BabaiDiameter.Testing (Scale)
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R b α t : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {v y : Matrix I I ℂ} {u : Settings α} {μ ν : Law G}

open Posterior Conjugacy

variable {S r a : ℝ}

theorem Estimate.outside (e : Estimate T M v (exp (-(2*s.W))) b)
    (m : Model (V.sets S) s.ε b M) (rs : R ≤ S)
    {l p : ℝ} (lp : 0 ≤ l) (fit : l+1 ≤ S)
    (sub : μ.support ⊆ V.sets l) (atom : Diffuse μ p)
    (vol : ((V.sets (l+1)).card:ℝ)*p ≤ exp (s.h/4)) :
    ‖cx μ (coefficient M (v*vᴴ))‖ ≤ (3/2)*exp (-s.W) := by
  have hi : μ.support ⊆ V.sets S := sub.trans (V.mono (by linarith only [fit]))
  have obs (u) (hu : u ∈ V.sets 1) (y) (hy : y ∈ μ.support) :
      y*1*u⁻¹ ∈ V.sets (l+1) := by
    rw [mul_one]
    exact V.mul lp zero_le_one (sub hy) (V.inv hu)
  have shift : Shift T μ 1 S :=
    ⟨rs,m.laws.one,hi,fun _ h => by rw [mul_one]; exact hi h,
      fun u hu y hy => V.mono fit (obs u hu y hy)⟩
  have bd := one_shift T.ν_mass atom (fun u hu => obs u (T.ν_support.subset hu))
  have co := e.wide_corr shift m (bd.trans (by
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left vol (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [s.hpos]))
  rw [m.laws.identity,Matrix.one_mul] at co
  have mn := avg_le _ _ (by have := s.np; omega) (by have := s.zp; positivity) co
  have id : cx μ (coefficient M (v*vᴴ)) = pair v (avg μ (fun x => M x*v)) := by
    rw [← vec_ip,avg_vec,ip_sumVec]
    simp only [vec_ip,← state_pair]
  rw [id]
  apply (pair_le _ _).trans
  rw [e.unit,one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← exp_nat_mul,Nat.cast_ofNat,show (2:ℝ)* -s.W = -(2*s.W) by ring]
  exact mn.trans (mul_le_mul_of_nonneg_right (by linarith only [s.zs]) (exp_pos _).le)

def Exposure (V : BallSystem G) (s : Scale) (r a : ℝ) : Prop :=
  ∀ x ∈ V.sets a, x ≠ 1 → ∃ c : ℝ, Central (V.sets r) x c ∧
    ((V.sets (2*r+a+1)).card:ℝ)*c ≤ exp (s.h/4)*(V.sets r).card

variable [Fintype G]

theorem Estimate.detect (e : Estimate T M v (exp (-(2*s.W))) b)
    (m : Model (V.sets S) s.ε b M) (rs : R ≤ S)
    (rp : 0 ≤ r) (ap : 0 ≤ a) (fit : 2*r+a+1 ≤ S)
    (vol : Exposure V s r a) :
    ∃ y : Matrix I I ℂ, y.frobeniusNorm = 1 ∧ y.opNorm^2 ≤ v.opNorm^2 ∧
      maxCoeff M (V.sets a) (y*yᴴ) ≤ 2*exp (-s.W) := by
  have ne : (V.sets r).Nonempty := ⟨_,V.one rp⟩
  let σ := unifOn _ ne
  have sub : σ.support ⊆ V.sets r := (support_unifOn _ _).subset
  obtain ⟨y,ay,bd,err⟩ := m.average e.unit e.cost σ
    (sub.trans (V.mono (by linarith only [fit,rp,ap])))
  refine ⟨y,ay,bd,maxCoeff_le (by positivity) ?_⟩
  intro x hx nx
  obtain ⟨c,cent,bound⟩ := vol x hx nx
  have conj (g) (hg : g ∈ σ.support) : g⁻¹*x ∈ V.sets S ∧ g⁻¹*x*g ∈ V.sets (2*r+a) := by
    have h := V.diff rp ap (sub hg) hx
    exact ⟨V.mono (by linarith only [rp,fit]) h,
      V.mono (by linarith) (V.mul (add_nonneg rp ap) rp h (sub hg))⟩
  let μ := σ.map (fun g => g⁻¹*x*g)
  have atom : Diffuse μ (c*(1/(V.sets r).card)) := by
    simpa only [one_mul] using cent.translated sub (Diffuse.unif ne) 1
  have law : μ.support ⊆ V.sets (2*r+a) := by
    intro l hl
    obtain ⟨g,hg,rfl⟩ := Law.mem_support_map.mp hl
    exact (conj g hg).2
  have ub := e.outside m rs (by positivity) fit law atom (by
    rw [← mul_assoc,← mul_div_assoc,mul_one]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (V.positive rp))).mpr bound)
  unfold μ at ub
  rw [cx_map] at ub
  have close := err x (V.mono (by linarith only [rp,fit]) hx)
    (fun g hg => ⟨(conj g hg).1,V.mono (by linarith only [fit]) (conj g hg).2⟩)
  apply (norm_le_norm_sub_add _ (cx σ (fun g => coefficient M (v*vᴴ) (g⁻¹*x*g)))).trans
  have tiny := s.rel (show exp (-(3*s.W)) ≤ exp (-s.W)
    from exp_le_exp.mpr (by linarith only [s.wp]))
  linarith only [ub,close,tiny,mul_le_mul_of_nonneg_right s.zs (exp_pos (-s.W)).le,
    exp_pos (-s.W)]

end BabaiDiameter.LogLog.Screen
