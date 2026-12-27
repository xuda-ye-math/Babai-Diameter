import BabaiDiameter.Centralizers.Window

/-! The first large-class estimate forces all nonidentity elements in the smaller ball to have large classes. -/
set_option autoImplicit false
namespace BabaiDiameter.Centralizers
open Matrix Real Natural ShortClass Motion
variable {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
  {k X : ℝ} {S : Finset G} {v : G → ℝ}

def Estimate (v : G → ℝ) (R b : ℝ) : Prop :=
  ∀ x : G, LargeClass x → ∃ C : Finset G, (C.card:ℝ) ≤ exp b ∧
    ∀ g ∈ dispBall v R, g*x = x*g → g ∈ C

variable {H K V : Type*} [Group H] [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {p : H →* G} {ρ : H →* (V ≃ₗ[K] V)} (a : DenseCover p ρ)
  (h : Critical k X S v)
include a h

theorem exclude (large : 10^132 ≤ k) {b : ℝ} (small : b < log S.card / 8)
    (count : Estimate v (radiusScale k X^30) b) {x : G}
    (hx : x ∈ dispBall v (radiusScale k X^20)) (nx : x ≠ 1) : LargeClass x := by
  by_contra no
  have size := h.size
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨z,hz,many⟩ := low_support a h.nonabelian (generated h) size
    (by linarith only [h.regime.log_high]) (big h large) (cap h) (x:=x) (by rwa [unit]) nx no
  obtain ⟨C,c,cover⟩ := count z hz
  have cov : ∀ g ∈ (neighbourhood h).sets (X^10), g*z = z*g → g ∈ C :=
    fun g hg => cover g (outer h hg)
  have nn := h.regime.positive
  have pos : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨1,cov 1 ((neighbourhood h).one (by positivity)) (by rw [one_mul,mul_one])⟩)
  linarith only [many C cov,(log_le_log pos c).trans_eq (log_exp _),small,lower h]


end BabaiDiameter.Centralizers
