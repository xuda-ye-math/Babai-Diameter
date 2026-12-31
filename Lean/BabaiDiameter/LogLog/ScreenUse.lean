import BabaiDiameter.LogLog.ScreenCenter

/-! Applying the same detector to a uniform input or to a nonuniform
input supported on an almost invariant subspace. -/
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
open scoped Classical

variable [Fintype G] {w H S r a : ℝ} {d : Device α}

theorem Choice.detect (q : Choice d V w H R)
    (m : Model (V.sets S) (exp (-(50*w))) (b*d.factorBound) M) (rs : R ≤ S)
    {ρ : Matrix I I ℂ} (st : ρ ∈ states I) (cost : ρ.opNorm ≤ b)
    (gap : maxCoeff M (V.sets 2) ρ ≤ 1-α)
    (thin : Thin V R (H/(d.K*w))) (rp : 0 ≤ r) (ap : 0 ≤ a) (fit : 2*r+a+1 ≤ S)
    (vol : ∀ x ∈ V.sets a, x ≠ 1 →
      log ((V.sets (2*r+a+1)).card:ℝ)-log ((V.sets r).card:ℝ)+center V (2*r) x ≤ H/4) :
    ∃ ω : Matrix I I ℂ, ω ∈ states I ∧ ω.opNorm ≤ b*d.C ∧
      maxCoeff M (V.sets a) ω ≤ 2*exp (-w) := by
  have ok := q.T.regular (fun x hx nx => (thin x hx nx).trans q.lo)
  rw [← q.err] at m
  obtain ⟨v,e,op⟩ := q.setup.complete ok (m.smaller rs (by linarith only [q.T.outer]))
    st cost ((maxCoeff_mono q.T.subset).trans gap)
  have expose : Exposure V q.s r a := by
    intro x hx nx
    refine ⟨_,central V x rp le_rfl,?_⟩
    have pl : 0 < ((V.sets (2*r+a+1)).card:ℝ) := Nat.cast_pos.mpr (V.positive (by positivity))
    have pr : 0 < ((V.sets r).card:ℝ) := Nat.cast_pos.mpr (V.positive rp)
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul pl.ne' (exp_pos _).ne',log_mul (exp_pos _).ne' pr.ne',log_exp,log_exp,q.eq]
    linarith only [vol x hx nx]
  obtain ⟨y,ay,oy,small⟩ := e.detect m rs rp ap fit expose
  rw [q.height] at small
  exact ⟨y*yᴴ,density ay,(op_square _).trans_le (oy.trans op),small⟩

theorem Choice.local_state (q : Choice d V w H R)
    (m : Model (V.sets R) (exp (-(50*w))) (b*d.factorBound) M)
    {ρ : Matrix I I ℂ} (st : ρ ∈ states I) (cost : ρ.opNorm ≤ b)
    (gap : maxCoeff M (V.sets 2) ρ ≤ 1-α)
    (thin : Thin V R (H/(d.K*w))) :
    ∃ ω : Matrix I I ℂ, ω ∈ states I ∧ ω.opNorm ≤ b*d.C ∧
      maxCoeff M (V.sets 2) ω ≤ 2*exp (-w) := by
  have t : Thin V R (q.s.ζ*q.s.n/100) := fun x hx nx => (thin x hx nx).trans q.lo
  rw [← q.err] at m
  obtain ⟨v,e,op⟩ := q.setup.complete (q.T.regular t) m st cost
    ((maxCoeff_mono q.T.subset).trans gap)
  have ex := thin_exposure q.T.toVolume q.T.outer
    (fun x hx nx => (t x hx nx).trans (by linarith only [q.s.small_loss,q.s.hpos]))
  obtain ⟨y,ay,oy,small⟩ := e.detect m le_rfl zero_le_one (by norm_num)
    (by linarith only [q.T.outer]) ex
  rw [q.height] at small
  exact ⟨y*yᴴ,density ay,(op_square _).trans_le (oy.trans op),small⟩

theorem Choice.flat [Nonempty I] (q : Choice d V w H R)
    (m : Model (V.sets R) (exp (-(50*w))) ((Fintype.card I:ℝ)⁻¹*d.factorBound) M)
    (gap : Gap (V.sets 2) α M) (thin : Thin V R (H/(d.K*w))) :
    ∃ ω : Matrix I I ℂ, ω ∈ states I ∧ ω.opNorm ≤ d.C/(Fintype.card I:ℝ) ∧
      maxCoeff M (V.sets 2) ω ≤ 2*exp (-w) := by
  obtain ⟨ρ,st,op,bd⟩ := uniform gap d.asmall
  rw [div_eq_inv_mul]
  exact q.local_state m st op bd thin

end BabaiDiameter.LogLog.Screen
