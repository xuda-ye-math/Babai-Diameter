import BabaiDiameter.LogLog.LocalVisible
import BabaiDiameter.Partitions.Three
import BabaiDiameter.Partitions.Ordinary

/-! Count a soluble table via local block permutations, column automorphisms,
phase profiles, and diagonal entries. The order of the ambient group is
unrestricted, including when establishing solubility of the permutation image. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup Blocks
variable {G I J : Type} [Group G] [Finite G] {S : Finset G} {V : BallSystem G}
  {s Y : ℝ} {m : ℕ}

theorem local_solubility {L : Type} [Group L] [Finite L] {ψ : G → L}
    (e : Lifts.Exact S (Y^40) ψ) (a : S.Nonempty)
    (endAt : Layers.term (Subgroup.closure (S:Set G)) m = ⊥)
    (size : log (Nat.card L) ≤ Y^10) (large : 100 ≤ Y) (cost : (4:ℝ)^m ≤ Y) :
    Layers.term (Subgroup.closure (ψ '' (S:Set G))) m = ⊥ := by
  let q : G →* Unit := 1
  obtain ⟨x,hx⟩ := a
  have onto : ∀ z, ∃ y ∈ S, q y = z := fun _ => ⟨x,hx,Subsingleton.elim _ _⟩
  have short : Layers.term (Subgroup.closure (S:Set G) ⊓ q.ker) m = ⊥ := by
    rw [show q.ker = ⊤ from MonoidHom.ker_one,inf_top_eq,endAt]
  have done := LocalLift.graph_end e onto short size large cost
  have k : (q.comp (Lifts.first S ψ)).ker = ⊤ :=
    top_unique fun _ _ => MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  rw [k] at done
  rw [← Lifts.image,← Subgroup.map_top,← Layers.map,done,Subgroup.map_bot]

variable [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}

namespace LocalVisible

theorem permutation_table [DecidableEq J] [Fintype J]
    {D : Subgroup G} {e : I → J} {σ : G → Equiv.Perm J} {χ : J → G → ℂˣ}
    (h : Columns.Setting V s Y D M e σ χ)
    (a : S.Nonempty) (short : S ⊆ V.sets s)
    (endAt : Layers.term (Subgroup.closure (S:Set G)) m = ⊥) (cost : (4:ℝ)^m ≤ Y) :
    Partitions.cost S σ ≤ 4 * Fintype.card I := by
  have : Nonempty J := h.model.dimension.map e
  let L := Subgroup.closure (σ '' (S:Set G))
  have done : Layers.term L m = ⊥ :=
    local_solubility (h.toSystem.toAction.exactOn short) a endAt (Detection.perm_size h)
      (by linarith only [h.chart.large]) cost
  have : Group.IsSolvable L := by
    refine ⟨m,?_⟩
    rw [← Layers.top,← map_eq_bot_iff_of_injective _ L.subtype_injective,
      Layers.map,Subgroup.map_top,Subgroup.range_subtype,done]
  let f : S → L := fun x => ⟨σ x,Subgroup.subset_closure ⟨x,x.2,rfl⟩⟩
  apply (Partitions.restrict a f (fun _ _ p => congrArg Subtype.val p)).trans
  apply (Primitive.permutations L J).trans
  rw [Nat.card_eq_fintype_card]
  linarith only [(Nat.cast_le.mpr (Detection.card h) : (Fintype.card J:ℝ) ≤ Fintype.card I)]

omit [Finite G] in
theorem diagonal_table (h : Chart V s Y M) (D : Subgroup G) :
    Partitions.Cap V s Y D (10^7 * Fintype.card I) := by
  intro A a sub short
  obtain ⟨U,u,d,f⟩ := h.diagonalize (Columns.axis D) (fun _ p _ q => Columns.axis_comm p q)
  let g := fun (x : A) (i : I) => Commuting.grid (d x i) (f.phase x i)
  have inj : Function.Injective g := fun x y e => Subtype.ext
    (Commuting.separate f (sub _ x.2) (short _ x.2) (sub _ y.2) (short _ y.2) (congrFun e))
  have b := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,
    show Fintype.card Commuting.Scale = 3000000 from Fintype.card_fin _] at b
  apply (log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr a)) (Nat.cast_le.mpr b)).trans
  rw [Nat.cast_pow,log_pow,mul_comm,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  push_cast
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3000000)]

theorem generated_table (h : Chart V s Y M) (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y)
    (gen : Subgroup.closure (V.sets s : Set G) = ⊤)
    (endAt : Layers.term (⊤ : Subgroup G) m = ⊥) (cost : (4:ℝ)^m ≤ Y) :
    log ((V.sets s).card:ℝ) ≤ 10^9 * Fintype.card I := by
  let q : G →* Unit := 1
  have k : q.ker = ⊤ := MonoidHom.ker_one
  obtain ⟨D,n,_,two,ctl,capt⟩ := capture q h.start (by linarith only [h.large]) vol gen
    (by rw [k]; exact endAt) cost
  obtain ⟨Z,z,J,d,e,σ,χ,u⟩ := Columns.setting h D two
  let : Fintype J := Fintype.ofSurjective e u.onto
  obtain ⟨E,R,w⟩ := u.common
  have cap (x) (p : Within V s Y 30 x) := capt x p (k.ge (Subgroup.mem_top _))
  have a : (V.sets s).Nonempty := Finset.card_pos.mp (V.positive h.start)
  obtain ⟨B,C,b,c,_,t,l⟩ := Partitions.three u w ctl cap a (Finset.Subset.refl _)
    (diagonal_table u.chart D)
  have perm := permutation_table u a (Finset.Subset.refl _) (by rw [gen]; exact endAt) cost
  linarith only [l,perm,Partitions.target u w b,Partitions.columns u c t,
    Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

end LocalVisible

theorem soluble_table (h : Chart V s Y M) (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y)
    (S : Finset G) (short : S ⊆ V.sets s)
    {m : ℕ} (endAt : Layers.term (Subgroup.closure (S:Set G)) m = ⊥) (cost : (4:ℝ)^m ≤ Y)
    (a : S.Nonempty) (_one : 1 ∈ S) (_symm : ∀ x ∈ S, x⁻¹ ∈ S) :
    log (S.card:ℝ) ≤ 10^9 * Fintype.card I := by
  let H := Subgroup.closure (S : Set G)
  let : Fintype H := Fintype.ofFinite _
  have endH : Layers.term (⊤ : Subgroup H) m = ⊥ := by
    rw [← map_eq_bot_iff_of_injective _ H.subtype_injective,Layers.map,
      Subgroup.map_top,Subgroup.range_subtype]
    exact endAt
  let f : S → (V.restrict H).sets s :=
    fun x => ⟨⟨x,Subgroup.subset_closure x.2⟩,V.mem_restrict.mpr (short x.2)⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun x => x.val.val) eq)
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at le
  have ctl : Layers.Controlled V s H := ⟨(S:Set G),rfl,Finset.coe_subset.mpr short⟩
  have volH := LocalVisible.restrict_volume (H:=H) (h.nn 50) le_rfl vol
  exact (log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr a)) (Nat.cast_le.mpr le)).trans
    (LocalVisible.generated_table (h.restrict H) volH (Sections.generate ctl h.start).gen endH cost)

end BabaiDiameter.LogLog
