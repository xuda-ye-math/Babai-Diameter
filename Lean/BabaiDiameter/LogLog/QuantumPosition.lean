import BabaiDiameter.LogLog.QuantumTwirlComm
import BabaiDiameter.Models.Separation

/-! A position in an ordered list. Its witnesses are fixed before the
letters and the subgroup elements of the random products are sampled. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker
open scoped commutatorElement

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
  {V : BallSystem G} {M : G → Matrix ι ι ℂ} {P C : ℝ}

structure Position (V : BallSystem G) (M : G → Matrix ι ι ℂ) (P C : ℝ) where
  H : Subgroup G
  D : Subgroup G
  le : D ≤ H
  normal : H ≤ Subgroup.normalizer (D : Set G)
  k : ℕ
  k2 : (2:ℝ) ≤ k
  kp : (k:ℝ) ≤ P
  large : 100*C ≤ Real.sqrt k
  x : Fin k → G
  y : Fin k → G
  hx : ∀ a, x a ∈ H ∧ x a ∈ V.sets (P^100)
  hy : ∀ a, y a ∈ H ∧ y a ∈ V.sets (P^100)
  τ : Law G
  supp : ∀ g ∈ τ.support, g ∈ D ∧ g ∈ V.sets (P^600000)
  near : ∀ g ∈ H, g ∈ V.sets (P^112) →
    (sharp (M g) * choi (τ.map M) * (sharp (M g))ᴴ - choi (τ.map M)).traceNorm ≤ 1/P^50
  σ : Matrix (ι × ι) (ι × ι) ℂ
  E : Matrix (ι × ι) (ι × ι) ℂ
  state : State σ
  pos : 0 ≤ E
  small : E.trace.re ≤ 1/100
  dom : σ ≤ C • choi (τ.map M) + E
  coeff : ∀ a b e f, a ≠ b → e ≠ f →
    ‖(σ * (W (M ∘ x) (M ∘ y) e b a)ᴴ * W (M ∘ x) (M ∘ y) f b a).trace‖ ≤ 1 / (k:ℝ)

namespace Position

variable (p q : Position V M P C)

theorem nonempty : Nonempty (Fin p.k) :=
  Fin.pos_iff_nonempty.mp (Nat.cast_pos (α:=ℝ) |>.mp (by linarith [p.k2]))

def uniform : Law (Fin p.k) := by
  letI := p.nonempty
  exact unif (Fin p.k)

theorem uniform_mass (a : Fin p.k) :
    p.uniform.mass a = (Fintype.card (Fin p.k):ℝ)⁻¹ := by
  let := p.nonempty
  rw [uniform,mass_unif,one_div]

def Before : Prop :=
  q.H ≤ p.H ∧
    (∀ a, ∀ g ∈ q.H, ⁅p.x a,g⁆ ∈ Subgroup.centralizer (p.D : Set G)) ∧
    (∀ a, p.x a ∈ Subgroup.centralizer (q.D : Set G))

theorem same_action {g u : G} (hg : g ∈ p.H) (hu : u ∈ p.D) (a : Fin p.k)
    (hc : ⁅p.x a,g⁆ ∈ Subgroup.centralizer (p.D : Set G)) :
    g * p.x a * u * (p.x a)⁻¹ * g⁻¹ = p.x a * g * u * g⁻¹ * (p.x a)⁻¹ := by
  let z := g * p.x a
  have hn : z ∈ Subgroup.normalizer (p.D : Set G) := p.normal (p.H.mul_mem hg (p.hx a).1)
  have t : z * u * z⁻¹ ∈ p.D := (Subgroup.mem_normalizer_iff.mp hn u).mp hu
  have e := Subgroup.mem_centralizer_iff.mp hc _ t
  calc
    _ = z * u * z⁻¹ := by unfold z; group
    _ = ⁅p.x a,g⁆ * (z * u * z⁻¹) * ⁅p.x a,g⁆⁻¹ := by rw [← e,mul_inv_cancel_right]
    _ = _ := by unfold z; rw [commutatorElement_def]; group

end Position

/-- Only this restriction of the supplied local model will be needed.
Its radius covers five letters of length P^600000, and its error is
small enough to absorb products with up to P letters. -/
structure LabelData (V : BallSystem G) (M : G → Matrix ι ι ℂ) (P C : ℝ) : Prop where
  large : 10^30 ≤ P
  model : LocalModel (V.sets (P^600001)) (1/P^10) M
  dim : (Fintype.card ι:ℝ) ≤ P
  size : log (Nat.card G) ≤ P
  cl : 1 ≤ C
  cu : C ≤ P

namespace LabelData

theorem of_model [Nonempty ι] (large : 10^30 ≤ P)
    (h : LocalModel (V.sets (P^(10^7:ℕ))) (1/P^(10^7:ℕ)) M)
    (dim : (Fintype.card ι:ℝ)^10 ≤ P) (size : log (Nat.card G) ≤ P)
    (cl : 1 ≤ C) (cu : C ≤ P) : LabelData V M P C := by
  have hp : 1 ≤ P := by linarith
  have hd : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=ι))
  refine ⟨large,?_,?_,size,cl,cu⟩
  · exact h.restrict (V.mono (pow_le_pow_right₀ hp (by decide))) (V.one (by positivity))
      (fun _ f => V.inv f) (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hp (by decide)))
  · exact (le_self_pow₀ hd (by decide : (10:ℕ) ≠ 0)).trans dim

variable (d : LabelData V M P C)
include d

theorem one : 1 ≤ P := by linarith [d.large]
theorem pos : 0 < P := zero_lt_one.trans_le d.one

theorem scale {a b : ℕ} (ab : a ≤ b) : P^a ≤ P^b := pow_le_pow_right₀ d.one ab

theorem balls {a b : ℕ} (ab : a ≤ b) : V.sets (P^a) ⊆ V.sets (P^b) :=
  V.mono (d.scale ab)

theorem unit {a : ℕ} {g : G} (ha : a ≤ 600001) (hg : g ∈ V.sets (P^a)) :
    M g ∈ unitaryGroup ι ℂ :=
  d.model.unitary _ (d.balls ha hg)

end LabelData
end BabaiDiameter.LogLog.Quantum
