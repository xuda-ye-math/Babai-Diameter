import BabaiDiameter.Layers.Sparse

/-! Short normal generation using only the volume of one ball.
The doubling argument records actual representatives, so it also gives
a bound on the number of generators of every derived term in range. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.LocalDepth
open Real Subgroup Vtlean.NonVN
open scoped commutatorElement
variable {G H : Type*} [Group G] [Group H]

def Few (D : Subgroup G) (L : ℕ) : Prop :=
  ∃ A : Finset G, A.card ≤ L ∧ Subgroup.closure (A : Set G) = D

variable {D : Subgroup G} {L : ℕ}

theorem Few.map (h : Few D L) (f : G →* H) : Few (D.map f) L := by
  classical
  obtain ⟨A,card,eq⟩ := h
  refine ⟨A.image f,Finset.card_image_le.trans card,?_⟩
  rw [Finset.coe_image,← MonoidHom.map_closure,eq]

theorem Few.inside (h : Few D L) : Few (⊤ : Subgroup D) L := by
  classical
  obtain ⟨A,card,eq⟩ := h
  have sub : (A : Set G) ⊆ D := (Subgroup.closure_le D).mp eq.le
  let g : A → D := fun a => ⟨a.val,sub a.property⟩
  refine ⟨A.attach.image g,Finset.card_image_le.trans (Finset.card_attach.le.trans card),?_⟩
  apply map_subtype_inj.mp
  rw [MonoidHom.map_closure,Subgroup.map_top,range_subtype,Finset.coe_image,Set.image_image]
  have e : (fun a => D.subtype (g a)) '' (A.attach : Set A) = (A : Set G) := by
    ext x
    exact ⟨by rintro ⟨a,_,rfl⟩; exact a.property,
      fun hx => ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩⟩
  rw [e,eq]

private def Large (k : ℕ) (A : Finset G) := 2^k ≤ (ball A (k : ℝ)).card

private theorem Large.zero : Large 0 (∅ : Finset G) := by
  unfold Large
  rw [pow_zero]
  exact Finset.card_pos.mpr ⟨1,one_ball _ _⟩

private theorem Large.insert [DecidableEq G] {A : Finset G} {k : ℕ}
    (large : Large k A) {x : G} (out : x ∉ Subgroup.closure (A : Set G)) :
    Large (k+1) (insert x A) := by
  have far : x ∉ ball A ((k : ℝ)+k) := by
    intro mem
    obtain ⟨w,letters,_,rfl⟩ := (mem_ball_iff (by positivity)).mp mem
    apply out
    apply Subgroup.list_prod_mem
    intro y hy
    rcases letters y hy with a | a
    · exact subset_closure a
    · exact inv_inv y ▸ (Subgroup.closure (A : Set G)).inv_mem (subset_closure a)
  unfold Large
  rw [pow_succ',Nat.cast_succ]
  exact (Nat.mul_le_mul_left 2 large).trans (doubling_step (Nat.cast_nonneg k)
    (Finset.subset_insert x A) (Finset.mem_insert_self _ _) far)

variable {V : BallSystem G} {r : ℝ}

/-- A strict local volume inequality excludes all sequences of independent
choices of the indicated length. -/
def Small (V : BallSystem G) (L : ℕ) (r : ℝ) : Prop :=
  (V.sets ((L:ℝ)*r)).card < 2 ^ L

theorem Small.mono {s : ℝ} (h : Small V L r) (le : s ≤ r) : Small V L s :=
  (Finset.card_le_card (V.mono (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg L)))).trans_lt h

private theorem Small.impossible (h : Small V L r) (hr : 0 ≤ r) {A : Finset G}
    (sub : A ⊆ V.sets r) (big : Large L A) : False :=
  (Nat.not_le.mpr h) (big.trans (Finset.card_le_card (V.words hr (Nat.cast_nonneg L) sub)))

theorem Small.few (h : Small V L r) (hr : 0 ≤ r) (ctrl : Layers.Controlled V r D) :
    Few D L := by
  classical
  obtain ⟨S,gen,short⟩ := ctrl
  by_contra no
  have grow (k : ℕ) (hk : k ≤ L) :
      ∃ A : Finset G, (A : Set G) ⊆ S ∧ A.card ≤ k ∧ Large k A := by
    induction k with
    | zero => exact ⟨∅,by simp,le_rfl,Large.zero⟩
    | succ k ih =>
      obtain ⟨A,sub,card,big⟩ := ih (by omega)
      have fail : ¬ S ⊆ Subgroup.closure (A : Set G) := by
        intro ok
        apply no
        refine ⟨A,card.trans (by omega),?_⟩
        rw [← gen]
        exact le_antisymm (Subgroup.closure_mono sub) ((Subgroup.closure_le _).mpr ok)
      obtain ⟨x,hx,out⟩ := Set.not_subset.mp fail
      exact ⟨insert x A,by rw [Finset.coe_insert]; exact Set.insert_subset hx sub,
        (Finset.card_insert_le ..).trans (Nat.succ_le_succ card),big.insert out⟩
  obtain ⟨A,sub,_,big⟩ := grow L le_rfl
  exact h.impossible hr (Finset.coe_subset.mp (sub.trans short)) big

theorem Small.normal (h : Small V L r) (hr : 0 ≤ r) {S : Finset G} {E : Set G}
    (gen : Subgroup.closure (S : Set G) = ⊤)
    (short : conjugates S E L ⊆ (V.sets r : Set G)) :
    stage S E L = normalClosure E := by
  classical
  by_contra no
  have grow (k : ℕ) (hk : k ≤ L) :
      ∃ A : Finset G, (A : Set G) ⊆ conjugates S E k ∧ Large k A := by
    induction k with
    | zero => exact ⟨∅,by simp,Large.zero⟩
    | succ k ih =>
      obtain ⟨A,sub,big⟩ := ih (by omega)
      have fail : ¬ conjugates S E (k+1) ⊆ (stage S E k : Set G) := by
        intro ok
        have eq := stage_stable gen ((Subgroup.closure_le _).mpr ok : stage S E (k+1) ≤ stage S E k)
        exact no (le_antisymm stage_le_normalClosure (eq.ge.trans (stage_mono (by omega))))
      obtain ⟨x,hx,out⟩ := Set.not_subset.mp fail
      refine ⟨insert x A,?_,big.insert (fun a => out (Subgroup.closure_mono sub a))⟩
      rw [Finset.coe_insert]
      apply Set.insert_subset hx
      intro z hz
      obtain ⟨g,hg,y,hy,rfl⟩ := sub hz
      exact ⟨g,ball_mono (Nat.cast_le.mpr (Nat.le_succ _)) hg,y,hy,rfl⟩
  obtain ⟨A,sub,big⟩ := grow L le_rfl
  exact h.impossible hr (Finset.coe_subset.mp (sub.trans short)) big

theorem Small.next {s b : ℝ} (h : Small V L r) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (len : 2 * ((L:ℝ)*b) + 4*s ≤ r)
    (gen : Subgroup.closure (V.sets b : Set G) = ⊤)
    [D.Normal] (ctrl : Layers.Controlled V s D) : Layers.Controlled V r ⁅D,D⁆ := by
  obtain ⟨A,ha,sub⟩ := ctrl
  have short : conjugates (V.sets b) (Layers.pairs A) L ⊆ (V.sets r : Set G) := by
    rintro _ ⟨g,hg,_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    have u := V.words hb (Nat.cast_nonneg L) (Finset.Subset.refl (V.sets b)) hg
    have v := V.commutator hs hs (sub hx) (sub hy)
    exact V.mono (by linarith : 2*((L:ℝ)*b)+(2*s+2*s) ≤ r)
      (V.conjugate (by positivity) (by positivity) u v)
  refine ⟨_,?_,short⟩
  exact (h.normal (le_trans (by positivity) len) gen short).trans (Layers.normal_pairs ha)

end BabaiDiameter.LogLog.LocalDepth
