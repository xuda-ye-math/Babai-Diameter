import BabaiDiameter.LogLog.SegmentSquareWord

/-! The valid labels and the moment bound at each level. An eightfold
increase covers both the word length and the accumulated error. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Finset Quantum
open scoped Classical ComplexOrder MatrixOrder commutatorElement

namespace Squares

variable {I J G : Type}

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Group G]
   {U : G →* Matrix J J ℂ} {W : Matrix J I ℂ}
   {a ε : ℝ}

def rate (m : ℕ) : ℝ := 1 / (2:ℝ)^(2^m:ℕ) / 8

theorem rate_pos (m : ℕ) : 0 ≤ rate m := by unfold rate; positivity

theorem rate_le (m : ℕ) : rate m ≤ 1 := by
  unfold rate
  exact (div_le_self (by positivity) (by norm_num)).trans
    (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

theorem rate_next (m : ℕ) : rate (m+1) = 8*(rate m)^2 := by
  rw [rate,rate,pow_succ,pow_mul]
  ring

namespace Cloud

variable {V : BallSystem G} {d : Cloud G I} {σ : Law G} {M : G → Matrix I I ℂ}
  {r e b : ℝ}

def Fit (d : Cloud G I) (V : BallSystem G) (U : G →* Matrix J J ℂ)
    (W : Matrix J I ℂ) (r e : ℝ) : Prop :=
  ∀ i ∈ d.μ.support, d.x i ∈ V.sets r ∧ d.x i ≠ 1 ∧ ‖d.ζ i‖ = 1 ∧
    Word U W (d.x i) (d.A i) e

theorem activate (h : d.Fit V U W r e)
    (pass : ∀ x ∈ V.sets r, x ≠ 1 → ∀ y ∈ V.sets r, y ≠ 1 →
      9/10 ≤ σ.pr (fun g => ⁅g*x*g⁻¹,y⁆ ≠ 1)) : d.Active σ := by
  rw [Active,trial,Law.pr_prod']
  apply Law.const_le_ex_support
  intro p hp
  obtain ⟨x,y⟩ := Law.mem_support_prod.mp hp
  obtain ⟨hx,nx,_⟩ := h _ x
  obtain ⟨hy,ny,_⟩ := h _ y
  exact pass _ hx nx _ hy ny

theorem fit_step (h : d.Fit V U W r e) (active : d.Active σ) (rp : 0 ≤ r)
    (uni : ∀ g, U g ∈ unitaryGroup J ℂ) (short : σ.support ⊆ V.sets r)
    (letter : ∀ g ∈ σ.support, Word U W g (M g) e) :
    (d.step σ M).Fit V U W (8*r) (8*e) := by
  have pos : 0 < (d.trial σ).pr (fun p => d.label p ≠ 1) :=
    (by norm_num : (0:ℝ) < 9/10).trans_le active
  intro p hp
  obtain ⟨ha,ne⟩ := (Law.mem_support_cond pos (a:=p)).mp hp
  obtain ⟨hg,hp'⟩ := Law.mem_support_prod.mp ha
  obtain ⟨hi,hj⟩ := Law.mem_support_prod.mp hp'
  obtain ⟨hx,_,_,wx⟩ := h _ hi
  obtain ⟨hy,_,_,wy⟩ := h _ hj
  refine ⟨?_,ne,norm_one,wx.join wy (letter _ hg) uni⟩
  have len := V.conjugate rp rp (short hg) hx
  exact V.mono (by linarith only : 2*(2*r+r)+2*r ≤ 8*r)
    (V.commutator (by positivity) rp len hy)

theorem climb (h : d.Fit V U W a ε) (bound : Upper d.moment (1/16) b)
    (bn : 0 ≤ b) (ap : 0 ≤ a) (ep : 0 ≤ ε)
    (uni : ∀ g, U g ∈ unitaryGroup J ℂ) (short : σ.support ⊆ V.sets a)
    (letter : ∀ g ∈ σ.support, Word U W g (M g) ε) (n : ℕ)
    (pass : ∀ x ∈ V.sets ((8:ℝ)^n*a), x ≠ 1 → ∀ y ∈ V.sets ((8:ℝ)^n*a), y ≠ 1 →
      9/10 ≤ σ.pr (fun g => ⁅g*x*g⁻¹,y⁆ ≠ 1)) :
    ∃ f : Cloud G I, f.Fit V U W ((8:ℝ)^n*a) ((8:ℝ)^n*ε) ∧
      Upper f.moment (rate n) (32^n*b) := by
  induction n with
  | zero =>
    rw [show rate 0 = 1/16 by norm_num [rate]]
    simp only [pow_zero,one_mul]
    exact ⟨d,h,bound⟩
  | succ n ih =>
    have rp : 0 ≤ (8:ℝ)^n*a := by positivity
    have sub := V.mono (show (8:ℝ)^n*a ≤ (8:ℝ)^(n+1)*a by
      rw [pow_succ',mul_assoc]; exact le_mul_of_one_le_left rp (by norm_num))
    have ok := fun x hx nx y hy ny => pass x (sub hx) nx y (sub hy) ny
    obtain ⟨f,fit,est⟩ := ih ok
    have active := activate fit ok
    have del : ∀ g ∈ σ.support, Word U W g (M g) ((8:ℝ)^n*ε) :=
      fun g hg => (letter _ hg).mono (le_mul_of_one_le_left ep (one_le_pow₀ (by norm_num)))
    have sh := short.trans (V.mono (le_mul_of_one_le_left ap
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n:=n))))
    have next := fit_step fit active rp uni sh del
    have best := conditioned (d:=f) (fun i hi => (fit i hi).2.2.2.unit)
      (fun i hi => (fit i hi).2.2.1) M (fun g hg => (letter g hg).unit)
      est (rate_pos _) (rate_le _) (by positivity) active
    rw [rate_next,pow_succ' (8:ℝ) n,pow_succ' (32:ℝ) n,mul_assoc,mul_assoc,mul_assoc]
    exact ⟨_,next,best⟩

end Cloud
end Squares
end BabaiDiameter.LogLog.Bridge
