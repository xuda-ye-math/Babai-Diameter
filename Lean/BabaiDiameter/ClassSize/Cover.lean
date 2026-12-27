import BabaiDiameter.ClassSize.Drop
import BabaiDiameter.ClassSize.Commute

/-! Large commutators and intermediate support force a small centralizer. -/
set_option autoImplicit false
namespace BabaiDiameter
open Module Real OrbitSize ClassSize
open scoped commutatorElement
variable {H K V G : Type*} [Group H] [Group G] [Fintype G] [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def LargeClass (x : G) : Prop :=
  log (Nat.card (cen x)) ≤ (1-1/2^100)*log (Nat.card G)

namespace Natural
structure DenseCover (p : H →* G) (ρ : H →* (V ≃ₗ[K] V)) : Prop extends Cover p ρ where
  dense : 2*(finrank K V:ℝ)^2*log (Fintype.card K) ≤ 5*log (Nat.card G)

namespace DenseCover
variable [IsSimpleGroup G] {ρ : H →* (V ≃ₗ[K] V)} {p : H →* G}
  (a : DenseCover p ρ) (na : ¬ IsMulCommutative G)
include a

omit [IsSimpleGroup G] in
theorem finite : Finite H := by
  let : Finite V := finiteSpace K V
  apply Finite.of_injective (fun h : H => fun v : V => ρ h v)
  exact fun _ _ eq => a.injective (LinearEquiv.ext fun v => congrFun eq v)

include na

theorem of_far {x : H} (far : Far ρ x) : LargeClass (p x) := by
  let : Finite H := a.finite
  exact drop a.irreducible a.injective a.center.le a.onto na a.high a.dense far

theorem of_middle {x : H} (lo : (finrank K V:ℝ)/2^24 ≤ weight ρ x)
    (hi : weight ρ x ≤ finrank K V/10^5) : LargeClass (p x) := by
  let : Fintype H := @Fintype.ofFinite _ a.finite
  have ker : ρ.ker ≤ p.ker := by rw [(ρ.ker_eq_bot_iff).mpr a.injective]; exact bot_le
  have big := of_order a.irreducible a.onto ker a.high a.order
  have le := big.rare (U:=moved ρ x) (D:=moved ρ x) (by
    change weight ρ x + weight ρ x ≤ _
    linarith only [hi,a.high])
  obtain ⟨g,_,out⟩ := (unif H).exists_not_of_pr_lt_one (le.trans_lt (by norm_num))
  exact a.of_far na ((far_iff ρ x).mpr ⟨g,lo.trans (comm_rank ρ g x out)⟩)

theorem small_comm {x : H} (no : ¬ LargeClass (p x)) (g : H) :
    weight ρ ⁅g,x⁆ < finrank K V/2^24 :=
  lt_of_not_ge fun ge => no (a.of_far na ((far_iff ρ x).mpr ⟨g,ge⟩))

end DenseCover
end Natural
end BabaiDiameter
