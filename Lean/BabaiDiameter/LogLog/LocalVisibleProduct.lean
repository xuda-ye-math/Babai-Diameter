import BabaiDiameter.LogLog.LocalVisible
import BabaiDiameter.LogLog.ReducedFactors

/-! Transfer the visible-factor estimates to an arbitrary simple product
by restricting the chosen lifts to the subgroup of reduced factors. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup Blocks Detection
variable {G I : Type} [Group G] [Finite G] {V : BallSystem G} {s Y C : ℝ}

theorem LocalVisible.pullback {P K : Type} [Group P] [Group K] {q : G →* P}
    (e : K →* P) (inj : Function.Injective e) {S : Finset G}
    (onto : ∀ z, ∃ x ∈ S, q x = z) {m : ℕ}
    (endAt : Layers.term (Subgroup.closure (S:Set G) ⊓ q.ker) m = ⊥) :
    ∃ (H : Subgroup G) (p : H →* K) (U : Finset H),
      (∀ x ∈ U, x.val ∈ S) ∧ (∀ z, ∃ x ∈ U, p x = z) ∧
      Layers.term (Subgroup.closure (U:Set H) ⊓ p.ker) m = ⊥ := by
  let H := e.range.comap q
  let p := (MonoidHom.ofInjective inj).symm.toMonoidHom.comp (q.subgroupComap e.range)
  have pe (x : H) : e (p x) = q x.val :=
    congrArg e.range.subtype
      ((MonoidHom.ofInjective inj).apply_symm_apply (q.subgroupComap e.range x))
  let U := (Set.toFinite {x : H | x.val ∈ S}).toFinset
  have mem (x : H) : x ∈ U ↔ x.val ∈ S := Set.Finite.mem_toFinset _
  refine ⟨H,p,U,fun x => (mem x).mp,?_,?_⟩
  · intro z
    obtain ⟨x,hx,t⟩ := onto (e z)
    have m : x ∈ H := Subgroup.mem_comap.mpr ⟨z,t.symm⟩
    exact ⟨⟨x,m⟩,(mem _).mpr hx,inj ((pe _).trans t)⟩
  · have sub : (Subgroup.closure (U:Set H) ⊓ p.ker).map H.subtype ≤
        Subgroup.closure (S:Set G) ⊓ q.ker := by
      rw [Subgroup.map_inf _ _ _ H.subtype_injective,MonoidHom.map_closure]
      apply inf_le_inf
      · apply Subgroup.closure_mono
        rintro _ ⟨x,hx,rfl⟩
        exact (mem x).mp hx
      · rintro _ ⟨x,hx,rfl⟩
        apply MonoidHom.mem_ker.mpr
        change q x.val = 1
        rw [← pe x,MonoidHom.mem_ker.mp hx,map_one]
    rw [← map_eq_bot_iff_of_injective _ H.subtype_injective,Layers.map]
    exact bot_unique ((Layers.mono sub m).trans endAt.le)

variable {ι : Type} [Finite ι] {T : ι → Type} [∀ i, Group (T i)]
  [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] {q : G →* (∀ i, T i)}
  [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}

theorem visible_product (degree : Expenses.DegreeBound.{0} C) (ch : 1 ≤ C)
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (h : Chart V s Y M) (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y)
    (S : Finset G) (short : S ⊆ V.sets s) (onto : ∀ z, ∃ x ∈ S, q x = z)
    {m : ℕ} (endAt : Layers.term (Subgroup.closure (S:Set G) ⊓ q.ker) m = ⊥)
    (cost : (4:ℝ)^m ≤ Y) :
    ∃ H : ℝ, 0 ≤ H ∧ (Nat.card ι:ℝ) ≤ 2*H ∧
      log (Nat.card (∀ i, T i)) + log ((Nat.card ι).factorial) ≤ 1000*H*log (2+H) ∧
      H ≤ 30000*C*Fintype.card I ∧
      ∀ b : ℝ, Lower V s Y M b → H*b ≤ 30000*C*Fintype.card I*log (2*Fintype.card I)^2 := by
  obtain ⟨κ,f,U,g,u,t,e,inj,n,red,_,count,size,_⟩ := reduce_factors T na
  refine ⟨_,Layers.card_log _,count,size,?_⟩
  obtain ⟨H,p,A,sub,sur,done⟩ := LocalVisible.pullback e inj onto endAt
  let : Fintype H := Fintype.ofFinite _
  have volH := LocalVisible.restrict_volume (H:=H) (h.nn 50) le_rfl vol
  have small : A ⊆ (V.restrict H).sets s :=
    fun x hx => V.mem_restrict.mpr (short (sub x hx))
  obtain ⟨plain,gap⟩ := visible_factors degree ch n red (h.restrict H) volH A small sur done cost
  have eq : weightSum U Set.univ = log (Nat.card (∀ j, U j)) := by
    let : Fintype κ := Fintype.ofFinite _
    rw [weightSum,Set.Finite.toFinset_univ,ReducedFactors.log_product]
  rw [← eq]
  exact ⟨plain,fun b lo => gap b (lo.restrict H)⟩

end BabaiDiameter.LogLog
