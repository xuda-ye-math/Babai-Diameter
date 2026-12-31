import BabaiDiameter.LogLog.LocalVisibleTable
import BabaiDiameter.LogLog.ScaleSize

/-! Derived words in the graph of a local map, with simultaneous control of both projections. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Depth
open Subgroup Vtlean.NonVN Blocks Phases Real
open scoped commutatorElement

namespace Comparison
open Lifts Layers
variable {G L : Type} [Group G] [Finite G] [Group L] [Finite L] {S : Finset G} {ψ : G → L}
  {P : ℝ}

theorem source (S : Finset G) (ψ : G → L) :
    (⊤ : Subgroup (graph S ψ)).map (first S ψ) = closure (S : Set G) := by
  rw [← generate S ψ, MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (proj S ψ hy).1
  · intro hx
    obtain ⟨y,hy,e,_⟩ := lift S ψ hx
    exact ⟨y,hy,e⟩

theorem graph_size (S : Finset G) (ψ : G → L)
    (large : 10^10 ≤ P) (size : log (Nat.card G) ≤ P) (small : log (Nat.card L) ≤ P^2) :
    log (Nat.card (graph S ψ)) ≤ P^3 := by
  have k := log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (graph S ψ).card_le_card_group)
  rw [Nat.card_prod,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at k
  have le : P ≤ P^2 := le_self_pow₀ (by linarith) (by decide)
  linarith only [k,size,small,le,mul_le_mul_of_nonneg_right large (sq_nonneg P),sq_nonneg P]

omit [Finite G] in
theorem control_top {V : BallSystem G} (gen : Generating V S 1 P) : Controlled V 1 ⊤ :=
  ⟨(S : Set G), gen.gen, Finset.coe_subset.mpr gen.short⟩

theorem graph_control (S : Finset G) (ψ : G → L) (large : 10^10 ≤ P)
    (size : log (Nat.card G) ≤ P) (small : log (Nat.card L) ≤ P^2)
    {j : ℕ} (cost : (4:ℝ)^j ≤ P) :
    Controlled (wordBalls (letters S ψ)) (P^5) (term ⊤ j) := by
  have p : 1 ≤ P := by linarith
  have fit : (4:ℝ)^j * (1 + overhead 1 (P^3)) ≤ P^5 := by
    have h : 1 + overhead 1 (P^3) ≤ 7*P^3 := by
      have b := one_le_pow₀ (n:=3) p
      linarith only [b, Length.cost_le b (s:=1) zero_le_one]
    have nn := overhead_nn (X:=P^3) (s:=1) zero_le_one
    have a := mul_le_mul cost h (by positivity) (zero_le_one.trans p)
    have z : 0 ≤ P^4 := by positivity
    linarith only [a, z, mul_le_mul_of_nonneg_right large z]
  have gen : Generating (wordBalls (letters S ψ)) (letters S ψ) 1 (P^3) :=
    ⟨graph_size S ψ large size small, zero_le_one, subset_ball le_rfl, generate S ψ⟩
  exact gen.bound (i:=j) (l:=j) zero_le_one (control_top gen) le_rfl fit

theorem graph_generators (large : 10^10 ≤ P)
    (size : log (Nat.card G) ≤ P) (small : log (Nat.card L) ≤ P^2)
    (localMap : Exact S (P^40) ψ) {j : ℕ} (cost : (4:ℝ)^j ≤ P)
    (done : term (closure (ψ '' (S:Set G))) j = ⊥) :
    ∃ A : Finset G, A.Nonempty ∧ closure (A : Set G) = term (closure (S:Set G)) j ∧
      ∀ x ∈ A, x ∈ ball S (P^5) ∧ ψ x = 1 := by
  have p : 1 ≤ P := by linarith
  obtain ⟨B,hB,sub⟩ := graph_control S ψ large size small cost
  have ker : term (⊤ : Subgroup (graph S ψ)) j ≤ (second S ψ).ker := by
    rw [← Subgroup.map_eq_bot_iff, Layers.map, Subgroup.map_top, Lifts.image, done]
  let A := insert 1 (first S ψ '' B)
  refine ⟨(Set.toFinite A).toFinset, ⟨1,by simp [A]⟩, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset, show A = insert 1 (first S ψ '' B) from rfl, closure_insert_one,
      ← MonoidHom.map_closure, hB, Layers.map, source]
  · intro x hx
    have mem : x ∈ A := (Set.Finite.mem_toFinset _).mp hx
    rcases mem with rfl | ⟨y,hy,rfl⟩
    · exact ⟨one_ball _ _,localMap.one⟩
    have short : y ∈ ball (letters S ψ) (P^5) := sub hy
    have long := ball_mono (pow_le_pow_right₀ p (by decide : 5 ≤ 40)) short
    have byMem : y ∈ term (⊤ : Subgroup (graph S ψ)) j := by rw [← hB]; exact subset_closure hy
    have eq : second S ψ y = 1 := MonoidHom.mem_ker.mp (ker byMem)
    exact ⟨projects (by positivity : 0 ≤ P^5) short, (localMap.check long).trans eq⟩

end Comparison
end BabaiDiameter.LogLog.Depth
