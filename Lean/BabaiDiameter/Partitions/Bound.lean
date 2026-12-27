import BabaiDiameter.Partitions.Cost
import BabaiDiameter.Commuting.Plain
import BabaiDiameter.Commuting.Coefficients

/-! Bounding the logarithmic cost of records taking values in a short commuting set. -/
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

def Cap (V : BallSystem G) (s Y : ℝ) (D : Subgroup G) (U : ℝ) : Prop :=
  ∀ A : Finset G, A.Nonempty → (∀ x ∈ A, x ∈ axis D) →
    (∀ x ∈ A, Within V s Y 120 x) → log A.card ≤ U

theorem bound [Finite K] (h : Chart V s Y M) (cap : Cap V s Y D U) (r : Record V s Y (axis D) P f K)
    (a : A.Nonempty) (p : ∀ x ∈ A, P x) : cost A f ≤ Nat.card K * U := by
  classical
  obtain ⟨c,m,inj⟩ := r
  let B := (V.sets (s*Y^120)).filter (· ∈ axis D)
  have mem (x : A) (i : K) : c x i ∈ B :=
    mem_filter.mpr ⟨(m x (p x x.2) i).2,(m x (p x x.2) i).1⟩
  let k : A → K → B := fun x i => ⟨_,mem x i⟩
  have e : cost A f ≤ log (Nat.card (K → B)) := by
    apply restrict a k
    intro x y v
    exact inj _ (p x x.2) _ (p y y.2) (funext fun i => congrArg Subtype.val (congrFun v i))
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=B),Fintype.card_coe,Nat.cast_pow,log_pow] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact cap B ⟨1,mem_filter.mpr ⟨h.id _,(axis D).one_mem⟩⟩
    (fun _ q => (mem_filter.mp q).2) (fun _ q => (mem_filter.mp q).1)

theorem plain (h : Chart V s Y M) (D : Subgroup G) :
    Cap V s Y D (10^14*Fintype.card I) :=
  fun _ a p q => Commuting.plain h a p q (fun _ x _ y => axis_comm x y)

theorem small (h : Chart V s Y M) (D : Subgroup G) (p : Commuting.Small V s Y M τ)
    (lo : 0 ≤ τ) (hi : τ ≤ 1/20) :
    Cap V s Y D (300*(1+Fintype.card I*τ^2)*log Y) :=
  fun _ a r q => Commuting.small_count h p lo hi a r q (fun _ x _ y => axis_comm x y)

end BabaiDiameter.Partitions
