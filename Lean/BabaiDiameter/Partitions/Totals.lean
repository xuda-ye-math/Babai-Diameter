import BabaiDiameter.Partitions.Three
import BabaiDiameter.Partitions.Ordinary

/-! Combined cost of the three partitions with and without a coefficient bound. -/
set_option autoImplicit false
namespace BabaiDiameter.Partitions
open Finset
open Real (log log_le_log log_mul log_pow log_nonneg log_le_sub_one_of_pos)
variable {G α β K : Type*} [Group G] {A B : Finset G} {s Y τ U : ℝ}
  {V : BallSystem G} {f : G → α} {P : G → Prop}
open TestingRows Selection Columns Phases Blocks
open scoped commutatorElement
variable {I J : Type*} [Fintype I] [DecidableEq I]
  {M : G → Matrix I I ℂ} {e : I → J} {π : G → Equiv.Perm J}
  {D L : Subgroup G} {χ : J → G → ℂˣ} {T R : Set G} {b : Fin (depth Y) → G}
variable [DecidableEq J] (h : Setting V s Y D M e π χ)
  (w : Common V s Y D χ T R)
variable {x y : G}

variable [Fintype J] [Finite G] [D.Normal] {X : ℝ}
    (gen : Layers.Controlled V (s*Y^40) D)
    (capture : ∀ x, Within V s Y 30 x → x ∈ Subgroup.centralizer (D : Set G) → x ∈ D)
    (a : A.Nonempty) (sub : A ⊆ V.sets s)
include h w gen capture a sub

omit [D.Normal] in
theorem ordinary [Group.IsSolvable G] (size : log (Nat.card G) ≤ X)
    (big : 16 ≤ Y) (le : X ≤ Y) (pay : (4:ℝ)^Length.total X ≤ Y) :
    log A.card ≤ 10^15*Fintype.card I := by
  obtain ⟨B,C,b,c,_,q,r⟩ := three h w gen capture a sub (plain h.chart D)
  linarith only [r,permutation h a sub size big le pay,target h w b,columns h c q,
    Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

theorem encoded (r : Probes V s Y (axis D) π) (cap : Cap V s Y D U) (up : 0 ≤ U) :
    log A.card ≤ 500*log Y^2*U := by
  obtain ⟨B,C,b,c,p,q,o⟩ := three h w gen capture a sub cap
  obtain ⟨t,m⟩ := samples w h
  have l : ∀ x ∈ A, Within V s Y 10 x := fun x hx =>
    h.chart.mono (by simpa only [Within,pow_zero,mul_one] using sub hx : Within V s Y 0 x)
      (by decide)
  have f := bound h.chart cap (permutations h r) a l
  have g := bound h.chart cap (automorphisms w h m) b
    (fun _ u => (p _ u).mono h.toSystem.toAction (by decide))
  have t := bound h.chart cap (profiles m h.toSystem.toAction) c q
  simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at f g t
  have d : (depth Y:ℝ)+depth Y*depth Y+depth Y+1 ≤ 500*log Y^2 := by
    have z := depth_le h.large
    nlinarith only [z,log_large h.large,pow_le_pow_left₀ (Nat.cast_nonneg _) z 2]
  linarith only [o,f,g,t,mul_le_mul_of_nonneg_right d up]

end BabaiDiameter.Partitions
