import BabaiDiameter.Passes.Inputs
import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms

/-! Two numerical bounds for a single isomorphism type. -/
set_option autoImplicit false
namespace BabaiDiameter.Uniform
open FactorAction Real
variable {G H : Type*} [Group G] [Group H] {C D : ℝ} {b a n f p q d : ℕ}

def Outer (G : Type*) [Group G] (b : ℕ) : Prop :=
  ((inn G).index:ℝ) ≤ (2 + log (Nat.card G))^b

def Degree (G : Type*) [Group G] (C : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → Sections.Degree G (2*d^2) →
    log (Nat.card G) ≤ C * log (2*d)^2

structure Bounds (G : Type*) [Group G] (C : ℝ) (b : ℕ) : Prop where
  outer : Outer G b
  degree : Degree G C

theorem Outer.equiv (h : Outer G b) (e : H ≃* G) : Outer H b := by
  have eq : (inn H).index = (inn G).index :=
    Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv
  unfold Outer
  rw [eq,Nat.card_congr e.toEquiv]
  exact h

theorem Degree.equiv (h : Degree G C) (e : H ≃* G) : Degree H C := by
  intro d pos m
  rw [Nat.card_congr e.toEquiv]
  exact h d pos (m.equiv e.symm)

theorem Bounds.equiv (h : Bounds G C b) (e : H ≃* G) : Bounds H C b :=
  ⟨h.outer.equiv e,h.degree.equiv e⟩

theorem base (G : Type*) [Nonempty G] [Finite G] :
    2 ≤ 2 + log (Nat.card G) :=
  le_add_of_nonneg_right (log_nonneg (by exact_mod_cast Nat.card_pos))

theorem Bounds.mono [Finite G] (h : Bounds G C a) (le : C ≤ D) (ab : a ≤ b) :
    Bounds G D b :=
  ⟨le_trans h.outer (pow_le_pow_right₀ (le_trans (by norm_num) (base G)) ab),
    fun d p m => (h.degree d p m).trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))⟩

end BabaiDiameter.Uniform
