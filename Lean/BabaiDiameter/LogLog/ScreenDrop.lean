import BabaiDiameter.LogLog.ScreenLarge
import BabaiDiameter.LogLog.ScreenResidual

/-! The deficit of the second average absorbs the residual contribution
without splitting into cases on its size. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Screen
open Real Matrix HS Moments
open scoped ComplexOrder MatrixOrder

open BabaiDiameter.Testing (Scale)
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R b α t : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {v y : Matrix I I ℂ} {u : Settings α} {μ ν : Law G}

theorem Settings.factor (u : Settings α) : u.δ ≤ u.c/100 := by
  rw [u.ddef]
  have := mul_le_mul_of_nonneg_left u.cs u.cp.le
  linarith only [this,u.cp]

theorem Setup.strict (h : Setup u s) (floor : exp (-(3*s.W)) ≤ t)
    {A B P D : ℝ} (a : (1-4*u.η)*t ≤ A) (bnd : B ≤ (1+s.ζ)*t) (pn : 0 ≤ P)
    (compare : 3*A + 3*B - 2*D ≤ 4*((1+s.ζ/2)*t)+24*s.ε)
    (res : u.c*P ≤ 2*(A+B-2*D)) :
    (1-u.δ)*B + u.δ*P < (1-4*u.η)*t := by
  have tp := (exp_pos _).trans_le floor
  have dp := mul_pos u.dp tp
  have cp : 0 ≤ 1-u.δ-4/100 := by linarith only [u.factor,u.cs]
  have zs := mul_le_mul_of_nonneg_right (h.zeta.le.trans u.zd) tp.le
  rw [u.edef] at a ⊢
  linarith only [a,compare,res,mul_le_mul_of_nonneg_left bnd cp,s.rel floor,zs,dp,
    mul_le_mul_of_nonneg_right u.factor pn,mul_nonneg dp.le s.zp.le]

theorem Settings.ten (u : Settings α) (tp : 0 ≤ t) : t ≤ 10*t/u.c :=
  (le_div_iff₀ u.cp).mpr (by linarith only [mul_le_mul_of_nonneg_left u.cs tp,tp])

theorem Estimate.translated (e : Estimate T M v t b) (a : Seed T μ)
    {x : G} (hx : x ∈ V.sets 2) :
    (avg μ M*(M x*v)).frobeniusNorm^2 ≤ 2*t :=
  (e.fixed_mean (a.shift hx) (a.diffuse.mono s.diffuse)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [s.zs]) e.pos.le)

theorem Setup.drop (h : Setup u s) (e : Estimate T M v t b)
    (gap : t ≤ 1-α) (a : Seed T μ) (high : (1-4*u.η)*t ≤ (avg μ M * v).frobeniusNorm^2) :
    ∃ y : Matrix I I ℂ, y.frobeniusNorm = 1 ∧
      y.opNorm^2 ≤ v.opNorm^2/u.c ∧ y.opNorm^2 ≤ (1+3*u.δ*t/u.c)*v.opNorm^2 ∧
      maxCoeff M T.X (y*yᴴ) ≤ 10*t/u.c ∧
      ∀ ν, Seed T ν → (avg ν M * y).frobeniusNorm^2 < (1-4*u.η)*t := by
  have tp := e.pos
  have one : t ≤ 1 := by linarith only [gap,u.ap]
  have small : (1+s.ζ)*t ≤ 1-α/2 := by
    linarith only [gap,mul_le_mul_of_nonneg_left one s.zp.le,h.zeta.le.trans u.za,u.ap]
  have upper : (1+s.ζ)*t ≤ 3/2*t :=
    mul_le_mul_of_nonneg_right (by linarith only [s.zs]) tp.le
  obtain ⟨z,az,op,bd,test,seed⟩ := residual e.unit (a.op e.model) u.ap u.asmall tp
    ((e.plain a).trans small) ((e.plain a).trans upper)
  rw [← u.cdef] at op bd test seed
  obtain ⟨y,ay,oy,av,ev⟩ := mix_pair e.unit az u.dp.le u.ds
  have cp := u.cp
  have dp := u.dp
  have dn := sub_nonneg.mpr u.ds
  refine ⟨y,ay,oy.trans ?_,oy.trans ?_,maxCoeff_le (by positivity) ?_,?_⟩
  · have le : v.opNorm^2 ≤ v.opNorm^2/u.c :=
      (le_div_iff₀ cp).mpr (mul_le_of_le_one_right (sq_nonneg _) u.cs)
    exact (add_le_add (mul_le_mul_of_nonneg_left le dn)
      (mul_le_mul_of_nonneg_left op dp.le)).trans_eq (by ring)
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left bd dp.le)).trans_eq (by ring)
  · intro x hx _
    have dom := T.diff_dom (T.subset hx)
    have base := e.tested hx
    rw [state_pair] at base
    have bound := test (M x) (e.model.laws.norm_le dom) base (e.translated a (T.subset hx))
      (by rw [← e.model.laws.adjoint _ dom]; exact e.translated a (V.inv (T.subset hx)))
    rw [state_pair,ev]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg dn,Real.norm_of_nonneg dp.le]
    exact (add_le_add (mul_le_mul_of_nonneg_left (base.trans (u.ten tp.le)) dn)
      (mul_le_mul_of_nonneg_left bound dp.le)).trans_eq (by ring)
  · intro ν f
    rw [av]
    have d := (seed (avg ν M) (f.op e.model)
      ((e.plain f).trans (by linarith only [upper,tp]))).2
    exact h.strict e.floor high (e.plain f) (sq_nonneg _) (e.compare a f) d

end BabaiDiameter.LogLog.Screen
