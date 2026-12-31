import BabaiDiameter.LogLog.LocalLift
import BabaiDiameter.Detection.Mass
import BabaiDiameter.Detection.Subproduct
import BabaiDiameter.Detection.Subgroup

/-! Product detection for a local action with explicit kernel depth.
The order bound is used on the product and its subproducts only. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.LocalVisible
open Real Subgroup Sections Detection Vtlean.NonVN
open scoped Classical

variable {G L ι : Type} [Group G] [Finite G] [Group L] [Finite L]
  {S : Finset G} {ψ : G → L} {Y : ℝ} {m : ℕ}
  {T : ι → Type} [∀ i, Group (T i)] [Finite ι] [∀ i, Finite (T i)]
  {f : G →* (∀ i, T i)}

theorem projected_size (small : log (Nat.card (∀ i, T i)) ≤ Y) (A : Set ι) :
    log (Nat.card (∀ i : A, T i)) ≤ Y :=
  (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr
    (Nat.card_le_card_of_surjective _ (project_onto (T:=T) (J:=A))))).trans small

omit [Finite G] [Finite ι] [∀ i, Finite (T i)] in
theorem projected_end (endAt : Layers.term f.ker m = ⊥) (A : Set ι) :
    Layers.term (projectTo f A).ker m = ⊥ := by
  let H := Detection.above f A
  have sub : (projectTo f A).ker.map H.subtype ≤ f.ker := by
    rintro _ ⟨x,hx,rfl⟩
    apply MonoidHom.mem_ker.mpr
    change f x.val = 1
    rw [← project_eq x,MonoidHom.mem_ker.mp hx,map_one]
  rw [← map_eq_bot_iff_of_injective _ H.subtype_injective,Layers.map]
  exact bot_unique ((Layers.mono sub m).trans endAt.le)

variable [∀ i, IsSimpleGroup (T i)]

theorem active (na : ∀ i, ¬ IsMulCommutative (T i))
    {δ : (Lifts.second S ψ).range →* (∀ i, T i)} (e : Lifts.Exact S (Y^40) ψ)
    (a : ∀ z, ∃ x ∈ S, f x = z) (small : log (Nat.card (∀ i, T i)) ≤ Y)
    (large : 100 ≤ Y) (cost : (4:ℝ)^m ≤ Y)
    (eq : ∀ g, f (Lifts.first S ψ g) = δ ((Lifts.second S ψ).rangeRestrict g)) (i : ι) :
    ∃ u, Active δ m i u ∧ ∃ x ∈ ball S (Y^10), ψ x = u.val := by
  obtain ⟨v,nv⟩ := exists_ne (1:T i)
  let z := Pi.mulSingle i v
  have ne : z ≠ 1 := fun k =>
    nv (by simpa only [z,Pi.mulSingle_eq_same,Pi.one_apply] using congrFun k i)
  let A := factor T i
  have := block_perfect na ({i} : Set ι)
  obtain ⟨g,hg,mem,pr⟩ := Width.deep _ A.subtype (smaller small A) (by linarith) le_rfl cost
    (Lifts.graph_lift ψ a) A (fun x => x.2) ⟨z,inject_mem (Set.mem_singleton _) v⟩
  let r := (Lifts.second S ψ).rangeRestrict
  have k : δ (r g) = z := (eq g).symm.trans pr
  have inside : r g ∈ Layers.term (A.comap δ) m := by
    have b : (A.comap (f.comp (Lifts.first S ψ))).map r ≤ A.comap δ := by
      rintro _ ⟨x,hx,rfl⟩
      exact Subgroup.mem_comap.mpr (eq x ▸ (show f (Lifts.first S ψ x) ∈ A from hx))
    apply Layers.mono b
    rw [← Layers.map]
    exact ⟨g,mem,rfl⟩
  exact ⟨r g,⟨inside,fun h => ne (k.symm.trans (by rw [h,map_one]))⟩,
    _,Lifts.projects (by positivity) hg,
    e.check (ball_mono (pow_le_pow_right₀ (by linarith) (by decide : 10 ≤ 40)) hg)⟩

theorem split (na : ∀ i, ¬ IsMulCommutative (T i))
    (e : Lifts.Exact S (Y^40) ψ) (a : ∀ z, ∃ x ∈ S, f x = z)
    (endAt : Layers.term f.ker m = ⊥) (small : log (Nat.card (∀ i, T i)) ≤ Y)
    (size : log (Nat.card L) ≤ Y^10) (large : 100 ≤ Y) (cost : (4:ℝ)^m ≤ Y)
    {test : L → Prop} (ok : ∀ x ∈ ball S (Y^10), test (ψ x)) :
    ∃ J : Set ι, Visible (fun i : (Jᶜ : Set ι) => T i) (Lifts.second S ψ).range m test ∧
      ∀ z ∈ block T J, ∃ x ∈ ball S (Y^10), f x = z ∧ ψ x = 1 := by
  have short : Layers.term (Subgroup.closure (S:Set G) ⊓ f.ker) m = ⊥ :=
    bot_unique ((Layers.mono inf_le_right m).trans endAt.le)
  obtain ⟨N,n,β,d⟩ := local_detect e a short size large cost
  obtain ⟨J,ker,b,be⟩ := Sections.split na d.onto
  let δ := b.toMonoidHom.comp (QuotientGroup.mk' N)
  have ek : δ.ker = N := by
    ext u
    rw [MonoidHom.mem_ker]
    exact (map_eq_one_iff b b.injective).trans (QuotientGroup.eq_one_iff _)
  let p := (project T Jᶜ).comp f
  have a' : ∀ z, ∃ x ∈ S, p x = z := by
    intro z
    obtain ⟨v,rfl⟩ := project_onto (T:=T) (J:=Jᶜ) z
    obtain ⟨x,hx,rfl⟩ := a v
    exact ⟨x,hx,rfl⟩
  have := block_perfect na J
  refine ⟨J,⟨δ,b.surjective.comp (QuotientGroup.mk'_surjective N),by rw [ek,d.endAt],?_⟩,
    d.invisible e a small (by linarith) le_rfl cost _ (by rw [ker])⟩
  intro i
  have eq (g) : p (Lifts.first S ψ g) = δ ((Lifts.second S ψ).rangeRestrict g) :=
    (be _).symm.trans (congrArg b (d.equal g))
  obtain ⟨u,h,x,hx,t⟩ := active (f:=p) (δ:=δ) (fun i : (Jᶜ : Set ι) => na i.val)
    e a' (projected_size small Jᶜ) large cost eq i
  exact ⟨u,h,t ▸ ok x hx⟩

end BabaiDiameter.LogLog.LocalVisible
