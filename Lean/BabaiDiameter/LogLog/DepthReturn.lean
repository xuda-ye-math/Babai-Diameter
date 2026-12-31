import BabaiDiameter.LogLog.DepthReturnLift

/-! Exclude the many-root alternative by growth, then transfer the shorter
derived length back to a subtable of the original group. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real Subgroup Vtlean.NonVN
open scoped Classical

theorem Image.reduce {s : Scales} (huge : 10^600 ≤ s.q) {G : Type} [Group G] [Fintype G]
    [DecidableEq G] {b : ℝ} (fp : 1 ≤ b) (size : log b ≤ s.W)
    (A : Finset G) (unit : 1 ∈ A) (mass : b/(2*s.W^5) ≤ log (A.card:ℝ))
    (growth : ∀ L : ℝ, 1 ≤ L → log ((ball (diff A) L).card:ℝ) ≤ b*((s.R:ℝ)^1200*L)^(1/s.ℓ))
    {k : ℕ} (hi : (k:ℝ) ≤ 10^13*log b) (lo : 10^60*s.ℓ ≤ k)
    (p : Image s (diff A) k) :
    ∃ C : Finset G, C ⊆ A ∧ C.Nonempty ∧
      (1-3/(log s.P)^9)*log (A.card:ℝ) ≤ log (C.card:ℝ) ∧
      ∃ j : ℕ, j < k ∧ Layers.term (closure (diff C:Set G)) j = ⊥ := by
  have sub : A ⊆ diff A := fun x hx => mem_diff.mpr ⟨1,unit,x,hx,by simp⟩
  obtain ⟨large,a,i,r,t,n,m,ap,it,cover,tp,fit,ml,ms,small,tiny,cut,gain⟩ :=
    budget huge fp size mass hi lo
  obtain ⟨C,ca,ne,lb,roots⟩ :=
    p.roots A sub (Finset.Subset.refl _) large ap it cover tp fit ml ms small tiny
  refine ⟨C,ca,ne,lb,_,cut,roots.resolve_right ?_⟩
  intro many
  have one : 1 ≤ (1+2*((r+i:ℕ):ℝ)*m)*4^(r+i) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (one_le_pow₀ (by norm_num))
  exact gain.not_ge (many.trans (growth _ one))

theorem reduce {s : Scales} (w : World s) (f : Frame s) {b : ℝ}
    (fp : 1 ≤ b) (size : log b ≤ s.W) (B : Finset f.Q) (ne : B.Nonempty)
    (mass : b/(2*s.W^5) ≤ log (B.card:ℝ))
    (short : ∀ x ∈ diff B, x ∈ f.V.sets ((s.P:ℝ)^6))
    (growth : ∀ L : ℝ, 1 ≤ L → log ((ball (diff B) L).card:ℝ) ≤ b*((s.R:ℝ)^1200*L)^(1/s.ℓ))
    {k : ℕ} (hi : (k:ℝ) ≤ 10^13*log b) (lo : 10^60*s.ℓ ≤ k)
    (cost : (4:ℝ)^k ≤ s.P) (done : Layers.term (closure (diff B:Set f.Q)) k = ⊥) :
    ∃ E : Finset f.Q, E ⊆ B ∧ E.Nonempty ∧
      (1-3/(log s.P)^9)*log (B.card:ℝ) ≤ log (E.card:ℝ) ∧
      ∃ j : ℕ, j < k ∧ Layers.term (closure (diff E:Set f.Q)) j = ⊥ := by
  let J := closure (diff B:Set f.Q)
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨x,hx⟩ := ne
  obtain ⟨A,unit,eq⟩ := Return.center hx J subset_closure
  let translate (u : J) := x * J.subtype u
  have inj : Function.Injective translate :=
    (mul_right_injective x).comp J.subtype_injective
  have card : A.card = B.card := (Finset.card_image_of_injective A inj).symm.trans
    (congrArg Finset.card eq)
  have map : J.subtype '' (diff A:Set J) = (diff B:Set f.Q) := by
    rw [Return.difference J.subtype x,eq]
  have inc (u : J) (hu : u ∈ diff A) : J.subtype u ∈ diff B :=
    show J.subtype u ∈ (diff B:Set f.Q) from map ▸ Set.mem_image_of_mem _ hu
  have gen : closure (diff A:Set J) = ⊤ := by
    apply Subgroup.map_injective J.subtype_injective
    rw [MonoidHom.map_closure,map,Subgroup.map_top,Subgroup.range_subtype]
  have sol : Layers.term (⊤ : Subgroup J) k = ⊥ := by
    apply Subgroup.map_injective J.subtype_injective
    rw [Layers.map,Subgroup.map_top,Subgroup.range_subtype,Subgroup.map_bot]
    exact done
  obtain ⟨p⟩ := graph w f J.subtype J.subtype_injective (diff A)
    (Return.admissible unit gen) (fun u hu => short _ (inc u hu)) sol cost
  obtain ⟨C,ca,cn,big,j,lt,stop⟩ := Image.reduce w.large fp size A unit
    (by rw [card]; exact mass) (fun L le =>
      (Return.growth J.subtype J.subtype_injective inc le).trans (growth L le)) hi lo p
  refine ⟨C.image translate,?_,cn.image _,?_,j,lt,?_⟩
  · exact (Finset.image_subset_image (f:=translate) ca).trans_eq eq
  · rw [Finset.card_image_of_injective _ inj,← card]
    exact big
  · unfold translate
    rw [← Return.difference J.subtype x C,← MonoidHom.map_closure,← Layers.map,
      stop,Subgroup.map_bot]

end BabaiDiameter.LogLog.Depth
