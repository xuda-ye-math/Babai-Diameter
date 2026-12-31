import BabaiDiameter.LogLog.WindowSeed
import BabaiDiameter.LogLog.WindowReset

/-! One state of the argument which enlarges the alphabet. The volume
and the target rank are fixed at the beginning and are never reset. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Window
open Matrix Real Vtlean.NonVN
open scoped commutatorElement
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r : ℕ}
variable {U q : ℕ} {v₀ : G → ℝ}

def volume (k X : ℝ) (S : Finset G) :=
  log ((ball S (radiusScale k X ^ 3000)).card : ℝ)

def bound (k X : ℝ) (S : Finset G) := rankThreshold (k * log X) (volume k X S)

structure Setup (k X : ℝ) (U : ℕ) (S : Finset G) (v₀ : G → ℝ) : Prop where
  reg : Regime k X
  tiny : selectionError k ≤ 1/10^20
  integral : ∃ N : ℕ, X = N
  large : 100 ≤ U
  pay : 1000*(U:ℝ)^2 ≤ X
  adm : Admissible S
  vol : volume k X S ≤ (U:ℝ)
  ambient : log (Fintype.card G) ≤ exp X
  escape : ∀ x ∈ ball S (radiusScale k X ^ 2000), x ≠ 1 →
    ∃ y ∈ Subgroup.normalClosure ({x} : Set G), y ∉ ball S (radiusScale k X ^ 3000)
  central : ∀ x ∈ ball S (radiusScale k X ^ 2000), x ≠ 1 →
    ∀ y ∈ ball S (radiusScale k X ^ 2000), y ≠ 1 →
      y ∉ Subgroup.centralizer (Subgroup.normalClosure ({x} : Set G) : Set G)
  unit : l2Norm v₀ = 1
  detect : ∀ g, displacement v₀ g < 1 → g ∈ ball S (radiusScale k X ^ 1902)

structure Entry (s : Setup k X U S v₀) (q : ℕ) where
  t : q ≤ U
  A : Finset G
  adm : Admissible A
  small : (A.card:ℝ) ≤ 10*X+2*q
  short : A ⊆ ball S (radiusScale k X^1902)
  cover : S ⊆ ball A (⌈4*X⌉₊:ℝ)
  v : G → ℝ
  near : l2Norm (v-v₀) ≤ deviation q X
  mean : X^5 * walkScale k X * stepEnergy (unifOn A ⟨1,adm.unit⟩) v ≤ cost q X ^ 2
  x : G
  word : x ∈ ball A (startRadius X)
  ne : x ≠ 1
  init : ∀ E, (regularAction G).AdmissibleProjection (S ∪ A) (radiusScale k X) (bound k X S) E →
    (regularAction G).motion E x ≤ 2 / radiusScale k X
  high : energy v (referenceLaw s.reg adm) x (ceiling U X q) 0 ≤ 1/radiusScale k X^3200
  decay : energy v (referenceLaw s.reg adm) x (ceiling U X q) 0 ≤ exp (-4*(q:ℝ))

namespace Setup
variable (s : Setup k X U S v₀)
include s
omit [DecidableEq G]

theorem room : 2*(U:ℝ) ≤ X := (budget s.reg s.pay (Nat.zero_le _)).1
theorem le : (U:ℝ) ≤ X := by linarith only [s.room,Nat.cast_nonneg (α:=ℝ) U]
theorem q1 : 1 ≤ radiusScale k X := by linarith only [s.reg.scale_large]

omit [Fintype G] s in
theorem volume_nonneg : 0 ≤ volume k X S :=
  log_nonneg (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨1,one_ball _ _⟩))

theorem maxrank : (bound k X S : ℝ) ≤ X^2 :=
  s.reg.rank_bound volume_nonneg (s.vol.trans s.le)

theorem in_volume (h : A ⊆ ball S (radiusScale k X^1902)) {a : ℝ} (p : 0 ≤ a)
    (le : a ≤ radiusScale k X^250) :
    log ((ball A a).card:ℝ) ≤ volume k X S := by
  apply log_le_log (card_pos _ _) (Nat.cast_le.mpr (Finset.card_le_card _))
  have qp : 0 < radiusScale k X := exp_pos _
  have hi : a * radiusScale k X^1902 ≤ radiusScale k X^3000 := by
    apply (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ radiusScale k X^1902)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ s.q1 (by decide)
  exact ((wordBalls S).words (by positivity) p h).trans (ball_mono hi)

theorem no_endpoints (h : A ⊆ ball S (radiusScale k X^1902)) (V : BallSystem G)
    (F : ℝ) (fp : 0 < F) : ¬ ManyEndpoints A V X (radiusScale k X) F (bound k X S) := by
  intro many
  exact (rankThreshold_strict (Y:=volume k X S) s.reg.parameter_positive).not_ge
    ((s.reg.endpoint_volume V fp many).trans (s.in_volume h (pow_nonneg (zero_le_one.trans s.q1) _) le_rfl))

theorem volA (h : A ⊆ ball S (radiusScale k X^1902)) :
    log ((ball A (walkScale k X * X^12)).card:ℝ) ≤ X := by
  have xp := s.reg.positive
  have wp := s.reg.walkScale_pos
  have q : 3 ≤ radiusScale k X := by linarith only [s.reg.scale_large]
  apply (s.in_volume h (by positivity) _).trans (s.vol.trans s.le)
  have a := mul_le_mul_of_nonneg_right q (pow_nonneg (zero_le_one.trans s.q1) 201)
  rw [← pow_succ'] at a
  apply le_trans _ (a.trans (pow_le_pow_right₀ s.q1 (by decide : 201+1 ≤ 250)))
  linarith only [s.reg.short_conjugate_length,sq_nonneg (radiusScale k X),
    mul_nonneg wp.le (pow_nonneg xp.le 12)]

end Setup

end BabaiDiameter.LogLog.Window
