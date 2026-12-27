import BabaiDiameter.Blocks.Central

/-! A finite set of representatives stabilizes once word growth stops. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}

theorem stationary (f : ℕ → ℕ) (lo : 0 < f 0) (hi : f n ≤ n) :
    ∃ k < n, f (k+1) ≤ f k := by
  by_contra! bad
  have step (k : ℕ) (p : k ≤ n) : k < f k := by
    induction k with
    | zero => exact lo
    | succ i ih => exact lt_of_le_of_lt (ih (Nat.le_of_succ_le p)) (bad i p)
  exact (step n le_rfl).not_ge hi

theorem covers (S : Set H) (F : ℕ → Set H)
    (finite : ∀ k, (F k).Finite) (mono : Monotone F) (one : 1 ∈ F 0)
    (step : ∀ k < n, ∀ x ∈ S, ∀ y ∈ F k, x*y ∈ F (k+1)) (bound : (F n).ncard ≤ n) :
    (Subgroup.closure S : Set H) ⊆ F n := by
  obtain ⟨k,p,c⟩ := stationary (fun j => (F j).ncard)
    ((Set.ncard_pos (finite _)).mpr ⟨1,one⟩) bound
  have eq := Set.eq_of_subset_of_ncard_le (mono (Nat.le_succ k)) c (finite _)
  have mul (x : H) (hx : x ∈ S) (y : H) (hy : y ∈ F k) : x*y ∈ F k :=
    eq.symm ▸ step k p x hx y hy
  have inv (x : H) (hx : x ∈ S) (y : H) (hy : y ∈ F k) : x⁻¹*y ∈ F k := by
    have a : (fun u => x*u) '' F k = F k :=
      Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr (mul x hx))
        (Set.ncard_image_of_injective _ (mul_right_injective x)).ge (finite _)
    obtain ⟨z,hz,rfl⟩ := (show y ∈ (fun u => x*u) '' F k by rwa [a])
    rwa [inv_mul_cancel_left]
  intro x hx
  apply mono p.le
  exact Subgroup.closure_induction_left (p:=fun y _ => y ∈ F k)
    (mono (Nat.zero_le k) one) (fun x hx y _ => mul x hx y) (fun x hx y _ => inv x hx y) hx

end BabaiDiameter.Columns
