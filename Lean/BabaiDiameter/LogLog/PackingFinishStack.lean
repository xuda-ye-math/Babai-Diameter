import BabaiDiameter.LogLog.PackingFinishFibers

/-! Pass to a table centralizing the commutators of the middle layers.
A matrix of commutators then detects the next centralizer condition. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Finset
open scoped Classical commutatorElement
namespace Finish

variable {G : Type} [Group G] {V : BallSystem G} {E : Finset G}
  {m : ℕ} {v s r L : ℝ}

structure Stack (V : BallSystem G) (v r : ℝ) (m : ℕ) (L : ℝ) where
  lo : 10 ≤ v
  lower : 2 ≤ r
  short : ShortChains (V.sets (10*r):Set G) m
  conj : Conjugates V v r m L
  arrays : Arrays V r m L
  B : ℕ → Finset G
  basic : ∀ l ≤ 16, 1 ∈ B l ∧ B l ⊆ V.sets r ∧ ∀ z ∈ B l, z⁻¹ ∈ B l
  shift : ∀ l < 16, ∀ g ∈ V.sets (v/2), ∀ z ∈ B l, g*z*g⁻¹ ∈ B (l+1)
  central : ∀ x ∈ B 16, ∀ y ∈ B 16, ∀ z ∈ B 16, Commute ⁅x,y⁆ z
  pairs : ∀ x ∈ V.sets 2, (∀ a ∈ B 0, Commute x a) →
    ∀ y ∈ V.sets 2, (∀ a ∈ B 0, Commute y a) → Commute x y

theorem diff_comm {a b x : G} (e : ⁅a,x⁆ = ⁅b,x⁆) : Commute (a⁻¹*b) x := by
  rw [commutatorElement_def,commutatorElement_def] at e
  exact OneNear.difference (mul_right_cancel e)

namespace Stack
variable (d : Stack V v r m L)

theorem nest {i j : ℕ} (ij : i ≤ j) (hi : j ≤ 16) : d.B i ⊆ d.B j := by
  induction j,ij using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j _ ih =>
    intro x hx
    simpa only [one_mul,inv_one,mul_one] using
      d.shift j hi 1 (V.one (by linarith only [d.lo])) x (ih (by omega) hx)

theorem radius {i : ℕ} (hi : i ≤ 16) : d.B i ⊆ V.sets r := (d.basic i hi).2.1

include d in
theorem long : V.sets 2 ⊆ V.sets (v/2) :=
  V.mono (by linarith only [d.lo])

theorem sample [Fintype G] (i : ℕ) (hi : i ≤ 16) :
    ∃ X : Finset G, X ⊆ d.B i ∧ X.card ≤ m ∧
      ∀ g ∈ V.sets (10*r), (∀ x ∈ X, Commute g x) → ∀ x ∈ d.B i, Commute g x :=
  tests d.short ((d.radius hi).trans (V.mono (by linarith only [d.lower] : r ≤ 10*r)))
    (fun _ h => h)

theorem first [Fintype G] (e : Pool V E) :
    ∃ Y : Finset G, Pool V Y ∧ log (E.card:ℝ) ≤ log (Y.card:ℝ) + L ∧
      ∀ u ∈ Y, ∀ x ∈ d.B 8, ∀ z ∈ d.B 8, Commute u ⁅x,z⁆ := by
  let S : Set G := {u | ∃ x ∈ d.B 8, ∃ z ∈ d.B 8, ⁅x,z⁆ = u}
  have sub : S.toFinset ⊆ V.sets (4*r) := by
    intro u hu
    obtain ⟨x,hx,z,hz,rfl⟩ := Set.mem_toFinset.mp hu
    have rn : 0 ≤ r := by linarith only [d.lower]
    exact V.mono (by linarith only : 2*r+2*r ≤ 4*r)
      (V.commutator rn rn (d.radius (by decide) hx) (d.radius (by decide) hz))
  have rep (g : G) (hg : g ∈ V.sets (v/2)) (u : G) (hu : u ∈ S.toFinset) :
      ∃ x ∈ d.B 16, ∃ z ∈ d.B 16, ⁅x,z⁆ = g*u*g⁻¹ := by
    obtain ⟨x,hx,z,hz,rfl⟩ := Set.mem_toFinset.mp hu
    refine ⟨_,d.nest (by decide : 9 ≤ 16) le_rfl (d.shift 8 (by decide) g hg x hx),
      _,d.nest (by decide : 9 ≤ 16) le_rfl (d.shift 8 (by decide) g hg z hz),?_⟩
    exact (map_commutatorElement (MulAut.conj g) x z).symm
  have comm : ∀ g ∈ V.sets (v/2), ∀ h ∈ V.sets (v/2),
      ∀ x ∈ S.toFinset, ∀ y ∈ S.toFinset, Commute (g*x*g⁻¹) (h*y*h⁻¹) := by
    intro g hg h hh u hu w hw
    obtain ⟨x,hx,z,hz,a⟩ := rep g hg u hu
    obtain ⟨y,hy,t,ht,b⟩ := rep h hh w hw
    rw [← a,← b]
    exact Ladder.commute (d.central y hy t ht x hx).symm (d.central y hy t ht z hz).symm
  obtain ⟨Y,pool,cost,_,center⟩ := e.centralize d.lower d.short d.conj S.toFinset sub comm
  exact ⟨Y,pool,cost,fun u hu x hx z hz =>
    center u hu _ (Set.mem_toFinset.mpr ⟨x,hx,z,hz,rfl⟩)⟩

theorem advance {a b x : G} (ha : a ∈ V.sets 2) (hb : b ∈ V.sets 2)
    (hx : x ∈ d.B 0) {Z : Finset G}
    (test : ∀ g ∈ V.sets (10*r), (∀ z ∈ Z, Commute g z) → ∀ z ∈ d.B 4, Commute g z)
    (eq : ∀ z ∈ Z, ⁅a*x*a⁻¹,z⁆ = ⁅b*x*b⁻¹,z⁆) :
    ∀ z ∈ d.B 3, Commute ⁅a⁻¹*b,x⁆ z := by
  let u := a*x*a⁻¹
  let w := b*x*b⁻¹
  have hu : u ∈ d.B 1 := d.shift 0 (by decide) a (d.long ha) x hx
  have hw : w ∈ d.B 1 := d.shift 0 (by decide) b (d.long hb) x hx
  have rn : 0 ≤ r := by linarith only [d.lower]
  have len : u⁻¹*w ∈ V.sets (10*r) :=
    V.mono (by linarith only [rn] : r+r ≤ 10*r)
      (V.diff rn rn (d.radius (by decide) hu) (d.radius (by decide) hw))
  have central := test _ len (fun z hz => diff_comm (eq z hz))
  have cu := central u (d.nest (by decide : 1 ≤ 4) (by decide) hu)
  have swap : w*u⁻¹ = u⁻¹*w := by
    calc
      _ = u*(u⁻¹*w)*u⁻¹ := by group
      _ = _ := by rw [← cu.eq]; group
  intro z hz
  have c := central _ (d.shift 3 (by decide) a (d.long ha) z hz)
  rw [← swap] at c
  have e := c.conj a⁻¹
  rw [show a⁻¹*(w*u⁻¹)*(a⁻¹)⁻¹ = ⁅a⁻¹*b,x⁆ by
    unfold u w
    rw [commutatorElement_def]
    group,show a⁻¹*(a*z*a⁻¹)*(a⁻¹)⁻¹ = z by group] at e
  exact e

end Stack
end Finish
end BabaiDiameter.LogLog.Packing
