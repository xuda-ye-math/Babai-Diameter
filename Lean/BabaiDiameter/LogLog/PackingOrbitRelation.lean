import BabaiDiameter.LogLog.PackingOrbitPoint

/-! The least nontrivial subdegree defines a symmetric invariant
relation. A single known neighbor limits the number of possible images. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing.Orbit
open Subgroup Equiv Real Finset Depth.Normalizer
variable {I : Type} {K : Subgroup (Perm I)} {r : ℕ} {x y : I}

def Transitive (K : Subgroup (Perm I)) : Prop :=
  ∀ x y : I, ∃ g ∈ K, g x = y

def Rich (K : Subgroup (Perm I)) : Prop :=
  ∀ S : Finset I, S.card ≤ 3 → ∀ b : I, b ∉ S → 100 ≤ (block (hold K S) b).ncard

def Near (K : Subgroup (Perm I)) (r : ℕ) (x y : I) : Prop :=
  (block (hold K {x}) y).ncard ≤ r

theorem transport [DecidableEq I] {g : Perm I} (hg : g ∈ K) (S : Finset I) (x : I) :
    (block (hold K (S.image g)) (g x)).ncard = (block (hold K S) x).ncard := by
  have eq : block (hold K (S.image g)) (g x) = g '' block (hold K S) x := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      have h : g⁻¹*u*g ∈ hold K S := by
        refine ⟨K.mul_mem (K.mul_mem (K.inv_mem hg) hu.1) hg,fun i hi => ?_⟩
        rw [Perm.mul_apply,Perm.mul_apply,hu.2 _ (mem_image_of_mem g hi)]
        simp
      exact ⟨_,⟨_,h,rfl⟩,by simp⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      have h : g*u*g⁻¹ ∈ hold K (S.image g) := by
        refine ⟨K.mul_mem (K.mul_mem hg hu.1) (K.inv_mem hg),?_⟩
        intro z hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        simp [hu.2 i hi]
      exact ⟨_,h,by simp⟩
  rw [eq,Set.ncard_image_of_injective _ g.injective]

theorem pair_transport {g : Perm I} (hg : g ∈ K) (x y : I) :
    (block (hold K {g x}) (g y)).ncard = (block (hold K {x}) y).ncard := by
  classical
  simpa only [image_singleton] using transport hg {x} y

theorem Near.map {g : Perm I} (h : Near K r x y) (hg : g ∈ K) :
    Near K r (g x) (g y) := by
  unfold Near
  rw [pair_transport hg]
  exact h

theorem Near.self (K : Subgroup (Perm I)) (rp : 1 ≤ r) (x : I) :
    Near K r x x := by
  have eq : block (hold K {x}) x = {x} := by
    ext y
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact (hold_single.mp hg).2
    · rintro rfl
      exact Depth.Normalizer.refl _ _
  unfold Near
  rw [eq,Set.ncard_singleton]
  exact rp

variable [Finite I]

theorem Near.symm (h : Near K r x y) (trans : Transitive K) : Near K r y x := by
  classical
  have full (z : I) : block K z = Set.univ := Set.eq_univ_of_forall (trans z)
  have eq : Nat.card (hold K {x}) = Nat.card (hold K {y}) := by
    apply Nat.eq_of_mul_eq_mul_left (block_pos K x)
    rw [block_mul,full,← full y,block_mul]
  have pair : hold (hold K {x}) {y} = hold (hold K {y}) {x} := by
    rw [← hold_insert,← hold_insert,Finset.pair_comm]
  have same : (block (hold K {x}) y).ncard = (block (hold K {y}) x).ncard := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := hold (hold K {x}) {y}))
    rw [block_mul,pair,block_mul,eq]
  exact same.ge.trans h

structure Least (K : Subgroup (Perm I)) (r : ℕ) : Prop where
  positive : 1 ≤ r
  lower : ∀ x y, x ≠ y → r ≤ (block (hold K {x}) y).ncard
  at_point : ∀ x, ∃ y, x ≠ y ∧ (block (hold K {x}) y).ncard = r

theorem least [Nontrivial I] (trans : Transitive K) : ∃ r, Least K r := by
  classical
  let q (n : ℕ) := ∃ x y : I, x ≠ y ∧ (block (hold K {x}) y).ncard = n
  obtain ⟨a,b,ne⟩ := exists_pair_ne I
  have has : ∃ n, q n := ⟨_,a,b,ne,rfl⟩
  obtain ⟨x,y,xy,h⟩ := Nat.find_spec has
  refine ⟨Nat.find has,?_,fun i j e => Nat.find_min' has ⟨i,j,e,rfl⟩,?_⟩
  · rw [← h]
    exact block_pos _ _
  · intro z
    obtain ⟨g,hg,rfl⟩ := trans x z
    exact ⟨g y,g.injective.ne xy,(pair_transport hg x y).trans h⟩

end BabaiDiameter.LogLog.Packing.Orbit
