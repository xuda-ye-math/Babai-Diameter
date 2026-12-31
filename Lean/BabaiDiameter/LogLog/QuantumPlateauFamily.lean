import BabaiDiameter.LogLog.QuantumPlateauFill

/-! A family records all admissible future left translates of a state.
An entropy update at x replaces each entry g by the average of the
entries at g and gx. This spends one unit of the radius. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Plateau

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]

structure Feasible (V : BallSystem G) (U : G →* Matrix ι ι ℂ) (E : Matrix ι ι ℂ)
    (d L a ε δ : ℝ) (A : Matrix ι ι ℂ) : Prop where
  state : State A
  supp : E*A = A
  cap : d*A.opNorm ≤ 2*L
  coeff : ∀ x ∈ V.sets a, x ≠ 1 → ‖(A*U x).trace‖ ≤ δ+4*ε

structure Family (V : BallSystem G) (U : G →* Matrix ι ι ℂ) (E : Matrix ι ι ℂ)
    (d L a ε δ : ℝ) (n : ℕ) (F : G → Matrix ι ι ℂ) : Prop where
  point : ∀ g ∈ V.sets (n*a), Feasible V U E d L a ε δ (F g)
  link : ∀ x ∈ V.sets a, ∀ g ∈ V.sets (n*a), x*g ∈ V.sets (n*a) →
    (F (x*g) - U x*F g*(U x)ᴴ).traceNorm ≤ 8*ε

variable {V : BallSystem G} {U : G →* Matrix ι ι ℂ} {E σ : Matrix ι ι ℂ}
  {d L a ε δ : ℝ} {n J : ℕ} {F : G → Matrix ι ι ℂ}

theorem Feasible.mix {A B : Matrix ι ι ℂ} (u : Feasible V U E d L a ε δ A)
    (v : Feasible V U E d L a ε δ B) (dp : 1 ≤ d) :
    Feasible V U E d L a ε δ (half A B) := by
  refine ⟨(fair u.state v.state).1,half_supp u.supp v.supp,half_cap dp u.cap v.cap,?_⟩
  intro x hx ne
  rw [half,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [u.coeff x hx ne,v.coeff x hx ne,
    norm_add_le (A*U x).trace (B*U x).trace]

theorem Family.step (h : Family V U E d L a ε δ (n+1) F) (dp : 1 ≤ d) (ap : 0 < a)
    {x : G} (hx : x ∈ V.sets a) :
    Family V U E d L a ε δ n (fun g => half (F g) (F (g*x))) := by
  have enlarge : ((n+1:ℕ):ℝ)*a = (n:ℝ)*a+a := by rw [Nat.cast_succ,add_mul,one_mul]
  have sub := V.mono (show (n:ℝ)*a ≤ ((n+1:ℕ):ℝ)*a by
    rw [enlarge]; exact le_add_of_nonneg_right ap.le)
  have shift {g} (hg : g ∈ V.sets (n*a)) : g*x ∈ V.sets (((n+1:ℕ):ℝ)*a) := by
    rw [enlarge]
    exact V.mul (by positivity) ap.le hg hx
  refine ⟨fun g hg => (h.point _ (sub hg)).mix (h.point _ (shift hg)) dp,?_⟩
  intro y hy g hg hyg
  have right := h.link _ hy _ (shift hg) (by rw [← mul_assoc]; exact shift hyg)
  change (half (F (y*g)) (F (y*g*x)) - U y * half (F g) (F (g*x)) * (U y)ᴴ).traceNorm ≤ _
  rw [mul_assoc y g x]
  have eq (W A B : Matrix ι ι ℂ) :
      W * half A B * Wᴴ = half (W*A*Wᴴ) (W*B*Wᴴ) := by
    rw [half,half,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  rw [eq]
  exact half_dist (h.link _ hy _ (sub hg) (sub hyg)) right

theorem unit_inv (uni : ∀ x, U x ∈ unitaryGroup ι ℂ) (g : G) : (U g)ᴴ = U g⁻¹ := by
  have h : (U g)ᴴ * U g = 1 := mem_unitaryGroup_iff'.mp (uni g)
  have e : U g * U g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [← Matrix.mul_one (U g)ᴴ,← e,← Matrix.mul_assoc,h,Matrix.one_mul]

theorem coefficient (uni : ∀ x, U x ∈ unitaryGroup ι ℂ) (ap : 0 < a)
    (small : ∀ x ∈ V.sets ((2*J+1)*a), x ≠ 1 → ‖trace (σ*U x)‖ ≤ δ)
    {g : G} (hg : g ∈ V.sets (J*a)) {A : Matrix ι ι ℂ}
    (close : (A - U g*σ*(U g)ᴴ).traceNorm ≤ 4*ε)
    (x : G) (hx : x ∈ V.sets a) (ne : x ≠ 1) : ‖(A*U x).trace‖ ≤ δ+4*ε := by
  have inside : g⁻¹*x*g ∈ V.sets ((2*J+1)*a) := by
    have h := V.conjugate (by positivity) ap.le (V.inv hg) hx
    rw [inv_inv] at h
    rw [add_mul,one_mul,mul_assoc]
    exact h
  have diff : g⁻¹*x*g ≠ 1 := by
    intro e
    have h := congrArg (fun z => g*z*g⁻¹) e
    simp only [mul_assoc g⁻¹ x g,mul_inv_cancel_left,mul_inv_cancel_right,mul_one,mul_inv_cancel] at h
    exact ne h
  apply (norm_le_norm_add_norm_sub' _ ((U g*σ*(U g)ᴴ)*U x).trace).trans
  apply add_le_add
  · rw [Matrix.mul_assoc _ (U g)ᴴ,trace_mul_cycle,trace_mul_comm _ σ,unit_inv uni,
      ← map_mul,← map_mul]
    exact small _ inside diff
  rw [← trace_sub,← Matrix.sub_mul,trace_mul_comm]
  exact (norm_trace_mul_le_traceNorm (opNorm_le_one_of_unitary (uni x)) _).trans close

end Plateau
end BabaiDiameter.LogLog.Quantum
