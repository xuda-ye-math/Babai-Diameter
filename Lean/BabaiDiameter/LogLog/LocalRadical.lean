import BabaiDiameter.LogLog.LocalRadicalDegree

/-! Local estimates using only the volume of one ball and the kernel
depth inside the generated table. The lifts need cover only the socle. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Subgroup Sections Detection Blocks

theorem local_radical {G I F : Type} [Group G] [Finite G] [Group F] [Finite F]
    [Fintype I] [DecidableEq I] {V : BallSystem G} {M : G → Matrix I I ℂ} {s Y : ℝ}
    (e : Estimates) (h : Chart V s Y M)
    (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y) (φ : G →* F) (red : Socle.Reduced F)
    (S : Finset G) (sub : S ⊆ V.sets s) (short : ∀ x ∈ Socle.soc F, ∃ y ∈ S, φ y = x)
    {m : ℕ} (endAt : Layers.term (Subgroup.closure (S:Set G) ⊓ φ.ker) m = ⊥)
    (cost : (4:ℝ)^m ≤ Y) :
    ∃ H : ℝ, 0 ≤ H ∧ H ≤ 30000*e.C*Fintype.card I ∧
      (∀ b : ℝ, Lower V s Y M b → H*b ≤ 30000*e.C*Fintype.card I*log (2*Fintype.card I)^2) ∧
      log (Nat.card F) ≤ (1+3*(e.b:ℝ))*1000*H*log (2+H) := by
  obtain ⟨ι,f,T,g,ft,st,na,⟨d⟩⟩ := red.split
  obtain ⟨L,q,ctl,lifts,stop⟩ := LocalVisible.socle_table φ S sub short endAt d
  let : Fintype L := Fintype.ofFinite _
  have bound := LocalVisible.restrict_volume (H:=L) (h.nn 50) le_rfl vol
  have onto (z) : ∃ x ∈ (V.restrict L).sets s, q x = z := by
    obtain ⟨x,hx,eq⟩ := lifts z
    exact ⟨x,V.mem_restrict.mpr hx,eq⟩
  have done := bot_unique ((Layers.mono
    (inf_le_right (a:=Subgroup.closure ((V.restrict L).sets s:Set L)) (b:=q.ker)) _).trans stop.le)
  obtain ⟨H,nn,_,size,plain,gap⟩ := visible_product e.degree e.large na (h.restrict L)
    bound _ (Finset.Subset.refl _) onto done cost
  obtain ⟨lo,hi⟩ := socle_aut e.outer na red d
  refine ⟨H,nn,plain,fun b low => gap b (low.restrict L),lo.trans (hi.trans ?_)⟩
  rw [← Nat.card_congr d.toEquiv]
  have pos : 0 ≤ log ((Nat.card ι).factorial) := log_nonneg (by
    exact_mod_cast Nat.factorial_pos (Nat.card ι))
  linarith only [mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ 1+3*(e.b:ℝ)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) e.b) pos]

theorem local_simple {G I F : Type} [Group G] [Finite G] [Group F] [Finite F]
    [Fintype I] [DecidableEq I] {V : BallSystem G} {M : G → Matrix I I ℂ} {s Y : ℝ}
    (e : Estimates) (h : Chart V s Y M)
    (vol : log ((V.sets (s*Y^50)).card:ℝ) ≤ Y) (φ : G →* F)
    (S : Finset G) (sub : S ⊆ V.sets s) (short : ∀ x ∈ Socle.soc F, ∃ y ∈ S, φ y = x)
    {m : ℕ} (endAt : Layers.term (Subgroup.closure (S:Set G) ⊓ φ.ker) m = ⊥)
    (cost : (4:ℝ)^m ≤ Y)
    {ι : Type} [Finite ι] {T : ι → Type} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
    (na : ∀ i, ¬ IsMulCommutative (T i))
    (d : (∀ i, T i) ≃* Socle.soc F) (i : ι) (other : ¬ IsAlternatingCopy (T i)) :
    log (Nat.card (T i)) ≤ 10^8*e.C*log (2*Fintype.card I)^2 := by
  obtain ⟨L,q,ctl,lifts,stop⟩ := LocalVisible.socle_table φ S sub short endAt d
  let : Fintype L := Fintype.ofFinite _
  have bound := LocalVisible.restrict_volume (H:=L) (h.nn 50) le_rfl vol
  have onto (z) : ∃ x ∈ (V.restrict L).sets s, q x = z := by
    obtain ⟨x,hx,eq⟩ := lifts z
    exact ⟨x,V.mem_restrict.mpr hx,eq⟩
  have degree := LocalVisible.factor_degree na (h.restrict L) bound
    (Sections.generate ctl h.start).gen onto stop cost i
  have : Nonempty I := h.model.dimension
  apply (Expenses.upper e.degree (na i) Fintype.card_pos degree other).trans
  have cn := zero_le_one.trans e.large
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left cn (by norm_num)) (sq_nonneg _)

end BabaiDiameter.LogLog
