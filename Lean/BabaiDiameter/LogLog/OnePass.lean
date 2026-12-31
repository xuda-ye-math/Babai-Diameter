import BabaiDiameter.LogLog.OneNear
import BabaiDiameter.LogLog.WidthPass

/-! Pass a short symmetric table to the next frame. A large subtable
survives injectively because the projection has small normal kernel. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN

theorem table_pass {s : Scales} (f : Frame s) (T B : Finset f.Q) (unit : 1 ∈ T)
    (symm : ∀ u ∈ T, u⁻¹ ∈ T) (sub : B ⊆ T) (big : 0 < log (B.card:ℝ))
    (short : T ⊆ f.V.sets s.short) {L : Subgroup f.Q}
    (gen : Subgroup.closure (T:Set f.Q) = L)
    (inj : ∀ N : Subgroup f.Q, N ≤ L → L ≤ Subgroup.normalizer (N:Set f.Q) → Small s.B N →
      ∀ u ∈ B, ∀ v ∈ B, u⁻¹*v ∈ N → u = v) :
    ∃ (g : Frame s) (p : View.Passage s.B f.view g.view L) (D : Finset g.Q),
      Admissible D ∧ log (B.card:ℝ) ≤ log (D.card:ℝ) ∧
      ∀ y, y ∈ D ↔ ∃ u : L, p.ρ u = y ∧ u.val ∈ T := by
  have many : 1 < B.card := by
    by_contra! h
    exact big.not_ge (log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast h))
  have mem (u : f.Q) (hu : u ∈ B) : u ∈ L := gen.le (Subgroup.subset_closure (sub hu))
  have non : ¬ Small s.B L := by
    intro sm
    apply many.not_ge
    apply Finset.card_le_one.mpr
    intro u hu v hv
    exact inj L le_rfl le_normalizer sm u hu v hv (L.mul_mem (L.inv_mem (mem _ hu)) (mem _ hv))
  have ctl : Controlled f.V s.short L := ⟨T,gen,Finset.coe_subset.mpr short⟩
  obtain ⟨g,p⟩ := Frame.descend ctl non
  obtain ⟨D,good,eq⟩ := passage_table T unit symm gen p
  let r : B → L := fun u => ⟨u.val,mem _ u.property⟩
  let d : B → D := fun u => ⟨p.ρ (r u),(eq _).mpr ⟨r u,rfl,sub u.property⟩⟩
  have one : Function.Injective d := by
    intro u v h
    have same : p.ρ (r u) = p.ρ (r v) := congrArg Subtype.val h
    have ker : (r u)⁻¹*r v ∈ p.ρ.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,same,inv_mul_cancel]
    exact Subtype.ext (inj _ (map_subtype_le p.ρ.ker) (Sparse.normal_image p.ρ.ker)
      (p.small_ker.map L.subtype) u u.property v v.property ⟨_,ker,rfl⟩)
  have count := Fintype.card_le_of_injective d one
  rw [Fintype.card_coe,Fintype.card_coe] at count
  exact ⟨g,p,D,good,log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr count),eq⟩

theorem one_pass {s : Scales} {e : Estimates} (ready : Exclude.Ready e s)
    (large : 10^600 ≤ s.q) (f : Frame s)
    {I : Type} [Fintype I] [DecidableEq I] {M : f.Q → Matrix I I ℂ}
    (data : Exclude.Data s f.V M)
    (ex : ∀ J : Subgroup f.Q, J.Normal →
      ((Small s.B J ∧ Controlled f.V ((s.P:ℝ)^30) J) ∨
        (∀ x ∈ J, x ∈ f.V.sets ((s.P:ℝ)^30))) → J = ⊥)
    {m : ℕ} (mp : 1 ≤ m) (ml : (m:ℝ) ≤ 10^501*s.W)
    (orb : ∀ (S : Finset f.Q) (x : f.Q), S ⊆ f.V.sets ((s.P:ℝ)^60) → x ∈ f.V.sets ((s.P:ℝ)^60) →
      ∃ F : Finset f.Q, F ⊆ ball S (m:ℝ) ∧ F.card < m ∧
        ∀ y ∈ f.V.sets ((s.P:ℝ)^60), (∀ g ∈ F, Commute y (g*x*g⁻¹)) →
          ∀ g ∈ Subgroup.closure (S:Set f.Q), Commute y (g*x*g⁻¹))
    (A : Finset f.Q) (adm : Admissible A) (al : A ⊆ f.V.sets ((s.P:ℝ)^6))
    (x y : f.Q)
    (sx : x ∈ f.V.sets ((s.P:ℝ)^6)) (sy : y ∈ f.V.sets ((s.P:ℝ)^6)) (nx : x ≠ 1) (ny : y ≠ 1)
    (comm : ∀ g : f.Q, Commute (g*x*g⁻¹) y)
    (V : BallSystem f.Q) {a b t : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (aa : A ⊆ V.sets a) (xb : x ∈ V.sets b) (hi : b+(2*(m:ℝ)+2+4*s.W^5)*a ≤ t)
    (fit : V.sets t ⊆ f.V.sets s.short) :
    ∃ (L : Subgroup f.Q) (g : Frame s) (p : View.Passage s.B f.view g.view L) (D : Finset g.Q),
      Admissible D ∧ log (A.card:ℝ)/(2*m:ℝ) ≤ log (D.card:ℝ) ∧
      (∀ y ∈ D, ∃ u : L, p.ρ u = y ∧ u.val ∈ V.sets t) ∧
      ∃ K : Subgroup f.Q, ¬ Small s.B K ∧ Controlled f.V ((s.P:ℝ)^9) K ∧
        K ≤ centralizer (L:Set f.Q) := by
  obtain ⟨T,B,unit,sym,sub,big,len,inj,cert⟩ :=
    one_near ready large f data ex mp ml orb A adm al x y sx sy nx ny comm
  have pos : 0 < (m:ℝ) := Nat.cast_pos.mpr mp
  have bp' := (div_pos adm.positive (by positivity : 0 < 2*(m:ℝ))).trans_le big
  have lt := (len V a b ap bp aa xb).trans (V.mono hi)
  obtain ⟨g,p,D,good,card,eq⟩ := table_pass f T B unit sym sub bp' (lt.trans fit) rfl inj
  refine ⟨_,g,p,D,good,big.trans card,?_,cert⟩
  intro z hz
  obtain ⟨u,hu,ht⟩ := (eq _).mp hz
  exact ⟨u,hu,lt ht⟩

end BabaiDiameter.LogLog
