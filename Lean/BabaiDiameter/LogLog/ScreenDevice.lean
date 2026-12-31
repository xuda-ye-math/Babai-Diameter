import BabaiDiameter.LogLog.ScreenBeyond
import BabaiDiameter.LogLog.ScreenDimension
import BabaiDiameter.LogLog.ScreenParameters
import BabaiDiameter.LogLog.Approx

/-! Uniform choices for a family of local models with a common gap. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Screen
open Real Matrix HS Moments
open scoped ComplexOrder MatrixOrder

open BabaiDiameter.Testing (Scale)
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R b α t : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {v y : Matrix I I ℂ} {u : Settings α} {μ ν : Law G}

open Conjugacy

structure Device (α : ℝ) extends Settings α where
  setup : ∀ {w H : ℝ}, K ≤ w → K*w^2 ≤ H →
    ∃ s : Scale, s.h = H ∧ s.W = w ∧ s.ε = exp (-(50*w)) ∧
      Nonempty (Setup toSettings s) ∧ s.ζ*(s.n:ℝ) ≤ H/w ∧
      H/(K*w) ≤ s.ζ*s.n/100 ∧
      ∃ n : ℕ, 0 < n ∧ s.h/1000 ≤ n*(s.ζ*s.n/100) ∧
        1+(n:ℝ)*2 ≤ w^3 ∧ 100*((1+(n:ℝ))*(1+n*2)) ≤ w^6

theorem device (ap : 0 < α) (a1 : α ≤ 1) : Nonempty (Device α) := by
  obtain ⟨u,h⟩ := parameters ap a1
  exact ⟨u,h⟩

def Settings.C (u : Settings α) := exp u.rate

theorem Settings.one (u : Settings α) : 1 ≤ u.C := one_le_exp u.rate_pos.le

theorem Settings.le_factor (u : Settings α) : u.C ≤ u.factorBound :=
  (le_div_iff₀ u.cp).mpr (mul_le_of_le_one_right (exp_pos _).le u.cs)

theorem Model.smaller {S : ℝ} (h : Model (V.sets S) s.ε b M) (rs : R ≤ S)
    (rn : 0 ≤ R) : Model (V.sets R) s.ε b M :=
  ⟨h.laws.restrict (V.mono rs) (V.one rn) (fun _ hx => V.inv hx) le_rfl,
    fun ha hb hc a cost => h.act_error (V.mono rs ha) (V.mono rs hb) (V.mono rs hc) a cost⟩

theorem uniform [Nonempty I] {A : Finset G} (gap : Gap A α M) (a1 : α ≤ 1) :
    ∃ ρ : Matrix I I ℂ, ρ ∈ states I ∧ ρ.opNorm ≤ (Fintype.card I:ℝ)⁻¹ ∧
      maxCoeff M A ρ ≤ 1-α := by
  let r := (Fintype.card I:ℝ)⁻¹
  have pos : 0 < (Fintype.card I:ℝ) := by positivity
  have rp : 0 ≤ r := (inv_pos.mpr pos).le
  refine ⟨r • (1 : Matrix I I ℂ),⟨PosSemidef.one.smul rp,?_⟩,?_,
    maxCoeff_le (sub_nonneg.mpr a1) ?_⟩
  · rw [trace_smul,trace_one,Complex.real_smul]
    simp only [r,Complex.ofReal_inv,Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (by positivity)
  · rw [opNorm_real_smul,abs_of_nonneg rp]
    exact mul_le_of_le_one_right rp opNorm_one_le
  · intro x hx nx
    rw [coefficient,Matrix.smul_mul,Matrix.one_mul,trace_smul,norm_smul,
      Real.norm_of_nonneg rp,show r = (Fintype.card I:ℝ)⁻¹ from rfl,inv_mul_le_iff₀ pos,mul_comm]
    exact gap x hx nx

variable [Fintype G]

theorem Setup.complete (h : Setup u s) (ok : T.Regular)
    (m : Model (V.sets R) s.ε (b*u.factorBound) M)
    {ρ : Matrix I I ℂ} (st : ρ ∈ states I) (cost : ρ.opNorm ≤ b)
    (gap : maxCoeff M T.X ρ ≤ 1-α) :
    ∃ v : Matrix I I ℂ, Estimate T M v (exp (-(2*s.W))) (b*u.factorBound) ∧
      v.opNorm^2 ≤ b*u.C := by
  have bp := (opNorm_nonneg _).trans cost
  obtain ⟨v,eq⟩ := state_factor st
  have a := state_factor_norm st eq
  rw [eq,op_square] at cost
  rw [eq] at gap
  obtain ⟨y,ay,bd,low⟩ := h.finish ok m bp a cost gap
  exact ⟨y,⟨ok,bd.trans (mul_le_mul_of_nonneg_left u.le_factor bp),m,ay,s.floor_order,low⟩,bd⟩

end BabaiDiameter.LogLog.Screen
