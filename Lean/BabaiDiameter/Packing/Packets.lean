import BabaiDiameter.Packing.Five
import BabaiDiameter.Reduction.Nonalternating

/-! Assign disjoint copies of the alternating group of degree five to the alternating factors. -/
set_option autoImplicit false
namespace BabaiDiameter.Packing
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}

def Packet (G : Type*) [Group G] (m : ℕ) : Prop :=
  (∃ h : (Fin m → Five) →* G, Function.Injective h) ∧
    (¬IsAlternatingCopy G ∨ log (Nat.card G) ≤ 10*m*log (10*m+1))

theorem packet (G : Type*) [Group G] : ∃ m, Packet G m := by
  by_cases h : IsAlternatingCopy G
  · obtain ⟨n,hn,⟨e⟩⟩ := h
    obtain ⟨a,inj⟩ := embed (n:=n) (ι:=Fin (n/5)) (by rw [Fintype.card_fin]; omega)
    refine ⟨n/5,⟨e.symm.toMonoidHom.comp a,e.symm.injective.comp inj⟩,Or.inr ?_⟩
    have pos : 0 < Nat.card G := Nat.card_pos_iff.mpr
      ⟨⟨1⟩,Finite.of_injective e e.injective⟩
    have t := alternating_order hn e
    have cap := log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr
      ((show Nat.card G ≤ n.factorial by omega).trans (Nat.factorial_le_pow n)))
    rw [Nat.cast_pow,log_pow] at cap
    have le : (n:ℝ) ≤ 10*(↑(n/5:ℕ):ℝ) := by exact_mod_cast (show n ≤ 10*(n/5) by omega)
    have low : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact cap.trans (mul_le_mul le
      (log_le_log (by linarith) (by linarith)) (log_nonneg low) (by positivity))
  · exact ⟨0,⟨1,fun _ _ _ => Subsingleton.elim _ _⟩,.inl h⟩

theorem collect (T : ι → Type*) [∀ i, Group (T i)] :
    ∃ m : ι → ℕ, (∀ i, Packet (T i) (m i)) ∧
      ∃ a : ((Σ i, Fin (m i)) → Five) →* (∀ i, T i), Function.Injective a := by
  choose m h using fun i => packet (T i)
  choose u inj using fun i => (h i).1
  let a : ((Σ i, Fin (m i)) → Five) →* (∀ i, T i) := {
    toFun := fun x i => u i (fun j => x ⟨i,j⟩)
    map_one' := funext fun i => (u i).map_one
    map_mul' := fun x y => funext fun i => map_mul (u i) (fun j => x ⟨i,j⟩) (fun j => y ⟨i,j⟩) }
  refine ⟨m,h,a,?_⟩
  intro x y t
  funext z
  obtain ⟨i,j⟩ := z
  exact congrFun (inj i (show u i (fun j => x ⟨i,j⟩) = u i (fun j => y ⟨i,j⟩)
    from congrFun t i)) j

end BabaiDiameter.Packing
