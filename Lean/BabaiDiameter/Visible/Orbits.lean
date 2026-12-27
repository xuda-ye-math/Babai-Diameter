import BabaiDiameter.Visible.Move

/-! The invariant union of orbits containing an isolated short factor. -/
set_option autoImplicit false
namespace BabaiDiameter.Visible
open Subgroup FactorAction Coordinates Records Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G ι : Type*} [Group G] {V : BallSystem G} {s t r X L : ℝ} {S : Finset G}
  {T : ι → Type*} [∀ i, Group (T i)] {i j : ι} {x y : G}
  {q : G →* MulAut (∀ i, T i)} {u : ∀ i, T i} {I M : Set ι}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  (na : ∀ i, ¬ IsMulCommutative (T i))

variable [DecidableEq ι]

def full (V : BallSystem G) (q : G →* MulAut (∀ i, T i)) (r : ℝ) (i : ι) : Prop :=
  ∀ y : T i, Pi.mulSingle i y ∈ (base V q).sets r

def seen (V : BallSystem G) (q : G →* MulAut (∀ i, T i)) (r : ℝ) : Set ι :=
  {j | ∃ (i : ι) (x : G), full V q r i ∧ perm na q x i = j}

theorem mem_seen (h : full V q r i) : i ∈ seen na V q r :=
  ⟨i,1,h,by rw [map_one]; rfl⟩

theorem invariant (V : BallSystem G) (q : G →* MulAut (∀ i, T i)) (r : ℝ) :
    Invariant na q (seen na V q r) := by
  intro x j
  constructor
  · rintro ⟨i,y,k,h⟩
    refine ⟨i,x⁻¹*y,k,?_⟩
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,h,Equiv.Perm.inv_eq_iff_eq]
  · rintro ⟨i,y,k,rfl⟩
    exact ⟨i,x*y,k,by rw [map_mul,Equiv.Perm.mul_apply]⟩

theorem move (a : perm na q x i = j) (h : full V q r i) (m : x ∈ V.sets t)
    (tn : 0 ≤ t) (rn : 0 ≤ r) : full V q (2*t+r) j := by
  subst j
  intro y
  obtain ⟨z,rfl⟩ := (route na q x i).iso.surjective y
  rw [← single na]
  exact rotate m (h z) tn rn

omit [∀ i, Finite (T i)] [DecidableEq ι] in
theorem reach [Finite G] (g : Generating V S s X) (sz : (Nat.card ι:ℝ) ≤ 2*X)
    (x : G) (i : ι) (q : G →* MulAut (∀ i, T i)) :
    ∃ y ∈ V.sets (2*X*s), perm na q y i = perm na q x i := by
  let D := Records.stabilizer na q i
  obtain ⟨y,m,h⟩ := Retention.representatives D g ↑x
  have p : y⁻¹*x ∈ D := QuotientGroup.eq.mp h
  exact ⟨y,V.mono (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (Records.size na q i)).trans sz) g.pos) m,
    (Records.same na).mpr ((fixes na).mp p)⟩

theorem seen_full [Finite G] (g : Generating V S s X) (sz : (Nat.card ι:ℝ) ≤ 2*X)
    (rn : 0 ≤ r) (m : j ∈ seen na V q r) : full V q (2*(2*X*s)+r) j := by
  obtain ⟨i,x,h,rfl⟩ := m
  obtain ⟨y,k,e⟩ := reach na g sz x i q
  exact move na e h k (mul_nonneg ((Nat.cast_nonneg _).trans sz) g.pos) rn

end BabaiDiameter.Visible
