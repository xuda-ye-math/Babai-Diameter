import BabaiDiameter.Records.Automorphisms

/-! Summing the automorphism cost on the invariant set. -/
set_option autoImplicit false
namespace BabaiDiameter.Records
open Subgroup FactorAction Coordinates
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G α β ι : Type*} [Group G] {V : BallSystem G} {s t r X : ℝ} {S : Finset G}
  {T : ι → Type*} [∀ i, Group (T i)] {i j : ι} {x y : G}
  {q : G →* MulAut (∀ i, T i)} {u : ∀ i, T i} {I M : Set ι}
universe u
variable {T : ι → Type u} [∀ i, Group (T i)] [Finite ι] [∀ i, Finite (T i)]
  [∀ i, IsSimpleGroup (T i)] {q : G →* MulAut (∀ i, T i)} {b : ℕ}

theorem pi_log {J : Type*} [Fintype J] (U : J → Type*) [∀ j, Finite (U j)]
    [∀ j, Nonempty (U j)] :
    log (Nat.card (∀ j, U j)) = ∑ j, log (Nat.card (U j)) := by
  rw [Nat.card_pi,Nat.cast_prod,Real.log_prod]
  exact fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'

noncomputable def amount (T : ι → Type*) (M : Set ι) :=
  log (Nat.card (∀ i : M, T i)) + log (Nat.factorial (Nat.card M))

theorem factorial_pos (n : ℕ) : 0 ≤ log (Nat.factorial n) :=
  log_nonneg (by exact_mod_cast (Nat.factorial_pos n))

theorem amount_nn (T : ι → Type*) [∀ i, Group (T i)] [∀ i, Finite (T i)] (M : Set ι) :
    0 ≤ amount T M := add_nonneg (Layers.card_log _) (factorial_pos _)

theorem table_cost (outer : Passes.OuterIndex.{u} b) (na : ∀ i, ¬ IsMulCommutative (T i))
    (M : Set ι) : log (Nat.card (Table T M)) ≤ (1+3*(b:ℝ))*amount T M := by
  classical
  let : Fintype M := Fintype.ofFinite _
  rw [Table,Nat.card_prod,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),Nat.card_perm,amount,
    pi_log (fun i : M => MulAut (T i)),pi_log (fun i : M => T i)]
  have e : (∑ i : M, log (Nat.card (MulAut (T i)))) ≤
      (1+3*(b:ℝ))*(∑ i : M, log (Nat.card (T i))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => log_aut outer (na i))
  linarith only [e,mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (factorial_pos (Nat.card M))]

end BabaiDiameter.Records
