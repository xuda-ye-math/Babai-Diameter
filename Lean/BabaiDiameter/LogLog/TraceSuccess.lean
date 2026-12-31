import BabaiDiameter.LogLog.TraceCost

/-! A simultaneous local test yields one subspace for the whole ball. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Trace
open Matrix Real Finset Balance Motion
open scoped ComplexOrder
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]

variable {X : ℕ} {Ω : Finset G} {V : BallSystem G} {s r ε : ℝ}
  {M : G → Matrix I I ℂ}

set_option maxRecDepth 15000 in
theorem success (modl : LocalModel Ω ε M) (sep : Separated Ω (1/20000) M)
    (large : 10^40 ≤ X) (dim : (Fintype.card I:ℝ) ≤ (X:ℝ)^3)
    (prec : ε ≤ 1/(X:ℝ)^1000)
    (sp : 0 ≤ s) (le : s*(X:ℝ)^1500 ≤ r) (dom : V.sets ((X:ℝ)^20000*r) ⊆ Ω)
    (vol : log ((V.sets (s*(X:ℝ)^1500)).card:ℝ) ≤ X)
    (sim : LocalTests V tests r Ω) {w : G} (hw : w ∈ V.sets s) (nw : w ≠ 1) :
    Success (V.sets s) M X := by
  by_contra miss
  have big : (10:ℝ)^40 ≤ X := by exact_mod_cast large
  have x : 1 ≤ (X:ℝ) := by linarith
  have sr := (le_mul_of_one_le_right sp (one_le_pow₀ x)).trans le
  have rp := sp.trans sr
  obtain ⟨m,scale,long⟩ := rounds big
  obtain ⟨fine,precise⟩ := fit_error big prec dim
  obtain ⟨v,vp,hv,small⟩ := boundary V large sp vol
  let t (i : ℕ) := factor^i*r
  have base (i : ℕ) : r ≤ t i := le_mul_of_one_le_left rp (one_le_pow₀ factor_low)
  have sub (i : ℕ) (h : i ≤ m) : V.sets (t i) ⊆ Ω :=
    (V.mono (mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ factor_low h).trans scale) rp)).trans dom
  have run (i : ℕ) (hi : i ≤ m) :
      ∃ z ∈ V.sets (t i), z ≠ 1 ∧ 2^i*(M z-1).frobeniusNorm ≤ (M w-1).frobeniusNorm := by
    induction i with
    | zero =>
      exact ⟨w,V.mono (sr.trans (base _)) hw,nw,by rw [pow_zero,one_mul]⟩
    | succ i ih =>
      obtain ⟨y,hy,ny,ly⟩ := ih (by omega)
      have dt : t (i+1) = 100*tests^2*t i := by
        unfold t
        rw [pow_succ',mul_assoc]
        rfl
      have budget : Budget V tests (t i) Ω ε M :=
        ⟨count.ge,rp.trans (base _),dt ▸ sub (i+1) hi,modl,sep,fine,precise,sim.mono (base _)⟩
      obtain ⟨z,hz,nz,lz⟩ := distill budget big dim prec sp vp
        (hv.trans (le.trans (base i))) small miss hy ny
      rw [dt]
      refine ⟨z,hz,nz,?_⟩
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        (by linarith only [lz] : 2*(M z-1).frobeniusNorm ≤ (M y-1).frobeniusNorm)
        (by positivity)).trans ly
  obtain ⟨z,hz,nz,lz⟩ := run m le_rfl
  have a := sep z (sub m le_rfl hz) nz 1 norm_one
  rw [one_smul] at a
  have b := (frobeniusNorm_le_opNorm_mul_sqrt_card (M w-1)).trans
    (mul_le_mul (deviation_op (modl.unitary _ (sub m le_rfl (V.mono (sr.trans (base _)) hw))))
      (floor_root big dim) (sqrt_nonneg _) (by norm_num))
  have low := mul_le_mul_of_nonneg_left (a.trans (opNorm_le_frobeniusNorm _))
    (by positivity : (0:ℝ) ≤ 2^m)
  linarith only [b,long,low,lz]

end BabaiDiameter.LogLog.Trace
