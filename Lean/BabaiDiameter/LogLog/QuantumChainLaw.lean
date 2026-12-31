import BabaiDiameter.LogLog.QuantumChainProbe

/-! The reversed word of fair bits. Each new bit inserts the current
letter on the right of a product of later letters. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Chain

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {M : G → Matrix I I ℂ} {r t k R ε γ : ℝ}
  {n : ℕ} {b : Fin n → G} {μ : Law G}

def extend (μ : Law G) (y : G) : Law G :=
  (unif Bool).bind fun bit => if bit then μ else μ.map (fun u => u*y)

def sample (M : G → Matrix I I ℂ) (μ : Law G) (p : G) :=
  mean μ (fun u => pure (M (u*p)))

omit [DecidableEq I] in
theorem sample_extend (M : G → Matrix I I ℂ) (μ : Law G) (y p : G) :
    sample M (extend μ y) p = (1/2:ℝ) • (sample M μ p + sample M μ (y*p)) := by
  rw [sample,extend,mean_bind,mean_avg,avg,Fintype.sum_bool]
  simp only [mass_unif,Fintype.card_bool,Nat.cast_ofNat,ite_true,Bool.false_eq_true,ite_false,
    mean_map,mul_assoc,sample,smul_add]

structure Valid (V : BallSystem G) (r : ℝ) (b : Fin n → G) (μ : Law G) : Prop where
  short : ∀ u ∈ μ.support, u ∈ V.sets ((n:ℝ)*r)
  comm : ∀ x, (∀ i, Commute x (b i)) → ∀ u ∈ μ.support, Commute x u

theorem start (V : BallSystem G) (r : ℝ) (b : Fin 0 → G) :
    Valid V r b (Law.pure 1) := by
  constructor
  · intro u hu
    rw [Law.support_pure,Finset.mem_singleton] at hu
    rw [hu,Nat.cast_zero,zero_mul]
    exact V.one le_rfl
  · intro x _ u hu
    rw [Law.support_pure,Finset.mem_singleton] at hu
    rw [hu]
    exact Commute.one_right x

theorem extend_cases {u y : G} (h : u ∈ (extend μ y).support) :
    u ∈ μ.support ∨ ∃ a ∈ μ.support, a*y = u := by
  obtain ⟨b,_,hb⟩ := Law.mem_support_bind.mp h
  cases b with
  | false => exact .inr (Law.mem_support_map.mp hb)
  | true => exact .inl hb

theorem Valid.step {b : Fin (n+1) → G} (v : Valid V r (fun i => b i.succ) μ)
    (hr : 0 ≤ r) (hy : b 0 ∈ V.sets r) : Valid V r b (extend μ (b 0)) := by
  constructor
  · intro u hu
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rcases extend_cases hu with h|⟨a,h,rfl⟩
    · exact V.mono (le_add_of_nonneg_right hr) (v.short _ h)
    · exact V.mul (by positivity) hr (v.short _ h) hy
  · intro x hx u hu
    have a := v.comm x (fun i => hx i.succ)
    rcases extend_cases hu with h|⟨z,h,rfl⟩
    · exact a _ h
    · exact (a _ h).mul_right (hx 0)

theorem noncommute {x y u : G} (hx : ¬ Commute x y) (hu : Commute x u) :
    ¬ Commute x (u*y) := by
  intro h
  have c := hu.inv_right.mul_right h
  rw [inv_mul_cancel_left] at c
  exact hx c

end Chain
end BabaiDiameter.LogLog.Quantum
