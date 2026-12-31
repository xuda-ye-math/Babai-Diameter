import BabaiDiameter.LogLog.PackingOrbitDrop

/-! Transfer a transitive action with large stabilizer orbits through
any surjection and relabel the point set by a finite ordinal. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing.Orbit
open Equiv Subgroup Depth.Normalizer

abbrev Targets {G : Type} [Group G] {n : ℕ} (p : G →* Perm (Fin n))
    (S : Finset (Fin n)) (b : Fin n) :=
  {y : Fin n // ∃ g, (∀ z ∈ S, p g z = z) ∧ p g b = y}

def Result (G : Type) [Group G] (d : ℕ) :=
  ∃ n : ℕ, 100 ≤ n ∧ n ≤ d ∧ ∃ p : G →* Perm (Fin n),
    (∀ i j, ∃ g, p g i = j) ∧
    ∀ S : Finset (Fin n), S.card ≤ 3 → ∀ b : Fin n, b ∉ S → 100 ≤ Nat.card (Targets p S b)

theorem pull {G H : Type} [Group G] [Group H] {c d : ℕ} (q : G →* H)
    (onto : Function.Surjective q) (le : c ≤ d) (good : Result H c) : Result G d := by
  obtain ⟨n,lo,hi,p,trans,many⟩ := good
  refine ⟨n,lo,hi.trans le,p.comp q,?_,?_⟩
  · intro i j
    obtain ⟨h,eq⟩ := trans i j
    obtain ⟨g,rfl⟩ := onto h
    exact ⟨g,eq⟩
  · intro S small b out
    have lift (u : Targets p S b) :
        ∃ g, (∀ z ∈ S, p (q g) z = z) ∧ p (q g) b = u.val := by
      obtain ⟨h,fix,e⟩ := u.property
      obtain ⟨g,rfl⟩ := onto h
      exact ⟨g,fix,e⟩
    let f : Targets p S b → Targets (p.comp q) S b := fun u => ⟨u.val,lift u⟩
    exact (many S small b out).trans (Nat.card_le_card_of_injective f
      (fun _ _ e => Subtype.ext (congrArg (fun u : Targets (p.comp q) S b => u.val) e)))

theorem direct {I : Type} [Finite I] {K : Subgroup (Perm I)} (big : Large K)
    (trans : Transitive K) (rich : Rich K) : Result K (Nat.card I) := by
  classical
  let _ := Fintype.ofFinite I
  have nt := large_degree big
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin _
  let p : K →* Perm (Fin n) := e.permCongrHom.toMonoidHom.comp K.subtype
  have action (g : K) (x : Fin n) : p g x = e (g.val (e.symm x)) := rfl
  have card : n = Nat.card I := (Nat.card_eq_fintype_card (α := I)).symm
  refine ⟨n,?_,card.le,p,?_,?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty I)
    exact (rich ∅ (by simp) x (by simp)).trans ((Set.ncard_le_card _).trans card.ge)
  · intro x y
    obtain ⟨g,hg,h⟩ := trans (e.symm x) (e.symm y)
    exact ⟨⟨g,hg⟩,by rw [action]; exact (congrArg e h).trans (e.apply_symm_apply y)⟩
  · intro S small b out
    let T := S.image e.symm
    have lo := rich T (Finset.card_image_le.trans small) (e.symm b) (by
      simpa [T,e.symm.injective.mem_finset_image] using out)
    rw [← Nat.card_coe_set_eq] at lo
    let A := block (hold K T) (e.symm b)
    have lift (y : A) : ∃ g, (∀ z ∈ S, p g z = z) ∧ p g b = e y.val := by
      obtain ⟨u,hu,h⟩ := y.property
      refine ⟨⟨u,hu.1⟩,fun z hz => ?_,congrArg e h⟩
      rw [action]
      exact (congrArg e (hu.2 _ (Finset.mem_image_of_mem e.symm hz))).trans (e.apply_symm_apply z)
    let f : A → Targets p S b := fun y => ⟨e y.val,lift y⟩
    exact lo.trans (Nat.card_le_card_of_injective f
      (fun _ _ h => Subtype.ext (e.injective (congrArg (fun y : Targets p S b => y.val) h))))

end BabaiDiameter.LogLog.Packing.Orbit
