import BabaiDiameter.LogLog.SparseAlgebra

/-! Conjugates indexed by a finite set of words. A short word in
the conjugates needs only a small subset of the original indices. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical commutatorElement

namespace Sparse

variable {G : Type} [Group G] {A F H : Finset G} {w z g : G} {i j m : ℕ}

def span (z : G) (F : Finset G) : Subgroup G :=
  Subgroup.closure ((fun g => g*z*g⁻¹) '' (F : Set G))

def alphabet (z : G) (F : Finset G) : Finset G := F.image (fun g => g*z*g⁻¹)

theorem span_mono (z : G) (le : F ⊆ H) : span z F ≤ span z H :=
  Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr le))

theorem generator (z : G) (h : g ∈ F) : g*z*g⁻¹ ∈ span z F :=
  Subgroup.subset_closure ⟨g,h,rfl⟩

theorem alphabet_span (z : G) (F : Finset G) :
    Subgroup.closure (alphabet z F : Set G) = span z F := by
  rw [alphabet,Finset.coe_image,span]

theorem span_ball (z : G) (A : Finset G) (i : ℕ) :
    span z (ball A (i:ℝ)) = stage A {z} i := by
  unfold stage span
  congr 1
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g,hg,z,rfl,rfl⟩
  rintro ⟨g,hg,y,hy,rfl⟩
  rw [Set.mem_singleton_iff.mp hy]
  exact ⟨g,hg,rfl⟩

theorem stage_conjugate (hx : w ∈ stage A {z} i) (hg : g ∈ ball A (j:ℝ)) :
    g*w*g⁻¹ ∈ stage A {z} (i+j) := by
  suffices h : stage A {z} i ≤ (stage A {z} (i+j)).comap (MulAut.conj g).toMonoidHom from h hx
  apply (closure_le _).mpr
  rintro _ ⟨u,hu,y,hy,rfl⟩
  apply mem_comap.mpr
  apply Subgroup.subset_closure
  refine ⟨g*u,?_,y,hy,?_⟩
  · rw [Nat.cast_add,add_comm]
    exact mem_ball_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _) hg hu
  · simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,mul_inv_rev,mul_assoc]

theorem used_list (l : List G)
    (letters : ∀ x ∈ l, x ∈ alphabet z F ∨ x⁻¹ ∈ alphabet z F) :
    ∃ U : Finset G, U ⊆ F ∧ U.card ≤ l.length ∧ l.prod ∈ span z U := by
  induction l with
  | nil => exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  | cons x l ih =>
    rw [List.forall_mem_cons] at letters
    obtain ⟨U,sub,le,h⟩ := ih letters.2
    have lit : ∃ u ∈ F, u*z*u⁻¹ = x ∨ u*z*u⁻¹ = x⁻¹ := by
      rcases letters.1 with ha|ha
      · obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp ha
        exact ⟨u,hu,.inl eq⟩
      obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp ha
      exact ⟨u,hu,.inr eq⟩
    obtain ⟨u,hu,eq⟩ := lit
    refine ⟨insert u U,Finset.insert_subset hu sub,?_,?_⟩
    · rw [List.length_cons]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right le _)
    rw [List.prod_cons]
    apply Subgroup.mul_mem _ _ (span_mono z (Finset.subset_insert u U) h)
    have gen := generator z (Finset.mem_insert_self u U)
    rcases eq with a|a
    · exact a ▸ gen
    exact (Subgroup.inv_mem_iff _).mp (a ▸ gen)

theorem used (hg : g ∈ ball (alphabet z F) (m:ℝ)) :
    ∃ U : Finset G, U ⊆ F ∧ U.card ≤ m ∧ g ∈ span z U := by
  obtain ⟨l,h,le,rfl⟩ := (mem_ball_iff (Nat.cast_nonneg m)).mp hg
  obtain ⟨U,sub,num,mem⟩ := used_list l h
  exact ⟨U,sub,num.trans (Nat.cast_le.mp le),mem⟩

/-- A conjugate generator belongs to the pullback of B along an inner
automorphism. The doubled radius makes each pullback normal in the span. -/
theorem collect {L B : Subgroup G} {r : ℝ} (rp : 0 ≤ r)
    (norm : L ≤ Subgroup.normalizer (B:Set G)) (hw : w ∈ B)
    (all : ∀ g ∈ ball A (2*r), g*w*g⁻¹ ∈ L) (sub : F ⊆ ball A r)
    {D : Subgroup (span w F)}
    (hit : ∀ K : Subgroup (span w F), K.Normal → (∃ p : K →* B, Function.Injective p) → K ≤ D) :
    D = ⊤ := by
  let V := span w F
  suffices h : V ≤ D.map V.subtype by
    apply top_unique
    intro y _
    obtain ⟨z,hz,e⟩ := h y.property
    exact (show z = y from Subtype.ext e) ▸ hz
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨g,hg,rfl⟩
  let c := (MulAut.conj g⁻¹).toMonoidHom
  let p := c.comp V.subtype
  have inL : V ≤ L.comap c := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨u,hu,rfl⟩
    apply mem_comap.mpr
    have r : g⁻¹*u ∈ ball A (2*r) := by
      rw [two_mul]
      exact mem_ball_mul rp rp (mem_ball_inv (sub hg)) (sub hu)
    simpa only [c,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,mul_inv_rev,mul_assoc]
      using all _ r
  have n : (B.comap p).Normal := by
    constructor
    intro x hx y
    rw [mem_comap,map_mul,map_mul,map_inv]
    exact (mem_normalizer_iff.mp (norm (show p y ∈ L from inL y.property)) _).mp hx
  have inj : Function.Injective p :=
    (MulAut.conj g⁻¹).injective.comp V.subtype_injective
  let x : V := ⟨_,generator w (show g ∈ F from hg)⟩
  have k : x ∈ B.comap p := by
    change g⁻¹*(g*w*g⁻¹)*(g⁻¹)⁻¹ ∈ B
    simpa [mul_assoc] using hw
  exact ⟨x,hit _ n ⟨_,p.subgroupComap_injective B inj⟩ k,rfl⟩

variable [Finite G]

theorem collect_soluble {L B : Subgroup G} {r : ℝ} (rp : 0 ≤ r)
    (norm : L ≤ Subgroup.normalizer (B:Set G)) (hw : w ∈ B)
    (all : ∀ g ∈ ball A (2*r), g*w*g⁻¹ ∈ L) (sub : F ⊆ ball A r)
    [Group.IsSolvable B] : Group.IsSolvable (span w F) := by
  let V := span w F
  obtain ⟨R,n,sol,red⟩ := Socle.radical V
  have eq : R = ⊤ := by
    apply collect rp norm hw all sub
    rintro K nK ⟨p,inj⟩
    have : Group.IsSolvable K := Group.isSolvable_of_isSolvable_injective inj
    exact maximal red K
  have : Group.IsSolvable (⊤ : Subgroup V) := eq ▸ sol
  exact Group.isSolvable_of_surjective (f:=(Subgroup.topEquiv (G:=V)).toMonoidHom)
    Subgroup.topEquiv.surjective

theorem collect_small {L B : Subgroup G} {r b : ℝ} (rp : 0 ≤ r)
    (norm : L ≤ Subgroup.normalizer (B:Set G)) (hw : w ∈ B)
    (all : ∀ g ∈ ball A (2*r), g*w*g⁻¹ ∈ L) (sub : F ⊆ ball A r)
    (sm : Small b B) : Small b (span w F) := by
  obtain ⟨D,d,hit⟩ := largest_small (G:=span w F) b
  have eq : D = ⊤ := by
    apply collect rp norm hw all sub
    rintro K n ⟨p,inj⟩
    apply hit _ n
    exact small_top.mp ((small_map p inj).mp ((small_top.mpr sm).subgroup le_top))
  exact small_top.mp (eq ▸ d)

end Sparse
end BabaiDiameter.LogLog
