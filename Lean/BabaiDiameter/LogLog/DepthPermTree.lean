import BabaiDiameter.LogLog.DepthLimit
import BabaiDiameter.LogLog.DepthSquare
import BabaiDiameter.LogLog.DepthEncode
import BabaiDiameter.LogLog.DepthTree

/-! Weighted motion gives a short commutator tree inside the generated permutation subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real Subgroup Vtlean.NonVN
open scoped commutatorElement

namespace Tree
variable {G H : Type} [Group G] [Group H]

theorem map_values (p : G →* H) {S : Set G} {T : Set H} (le : ∀ a ∈ S, p a ∈ T)
    {J : ℕ} {x : G} (hx : x ∈ values S J) : p x ∈ values T J := by
  induction J generalizing x with
  | zero => exact le x hx
  | succ J ih =>
    rw [values] at hx ⊢
    obtain ⟨y,hy,z,hz,rfl⟩ := hx
    exact ⟨p y,ih hy,p z,ih hz,(map_commutatorElement p y z).symm⟩

theorem project {S : Finset G} {T : Finset H} (p : G →* H) (le : ∀ a ∈ S, p a ∈ T)
    {r : ℝ} (nn : 0 ≤ r) {x : G} (hx : x ∈ ball S r) : p x ∈ ball T r := by
  have letters (a : G) (ha : a ∈ S) : p a ∈ ball T 1 := subset_ball le_rfl (le _ ha)
  simpa only [one_mul] using transport p zero_le_one nn letters hx

theorem nonzero {K : Subgroup G} {F : Finset K} (gen : closure (F:Set K) = ⊤)
    {J : ℕ} (non : Layers.term K J ≠ ⊥) :
    derived (normalClosure (F:Set K)) J ≠ ⊥ := by
  have eq : normalClosure (F:Set K) = ⊤ := top_unique (gen.ge.trans closure_le_normalClosure)
  rw [eq,derived_term]
  intro trivial
  apply non
  rw [← Subgroup.range_subtype K, ← Subgroup.map_top, ← Layers.map,trivial,Subgroup.map_bot]

end Tree

theorem perm_tree {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (T : Finset (Equiv.Perm I)) (w : I → ℝ) (nn : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = 1)
    (inv : ∀ g ∈ closure (T : Set (Equiv.Perm I)), ∀ i, w (g i) = w i)
    {P : ℝ} (large : 10^10 ≤ P) (dim : (Fintype.card I:ℝ) ≤ P)
    (size : log (Nat.card (Equiv.Perm I)) ≤ P^5)
    (move : ∀ g ∈ ball T (P^20), g ≠ 1 → 1/10 ≤ ∑ i, if g i = i then 0 else w i)
    {m J : ℕ} (lo : 10^10*(32:ℝ)^J*log P ≤ m) (ms : (m:ℝ) ≤ P)
    (small : (4:ℝ)^J ≤ P) (non : Layers.term (closure (T:Set (Equiv.Perm I))) J ≠ ⊥) :
    ∃ x ∈ values {v : Equiv.Perm I | ∃ a ∈ T, ∃ g ∈ ball T ((J:ℝ)*m), g*a*g⁻¹ = v} J, x ≠ 1 := by
  let K := closure (T:Set (Equiv.Perm I))
  let F := (Set.toFinite (K.subtype ⁻¹' (T:Set (Equiv.Perm I)))).toFinset
  have gen : closure (F:Set K) = ⊤ := by
    rw [show (F:Set K) = K.subtype ⁻¹' (T:Set (Equiv.Perm I)) from Set.Finite.coe_toFinset _]
    exact closure_preimage_eq_top _
  have letters : ∀ g ∈ F, K.subtype g ∈ T := by
    intro g hg
    change g ∈ K.subtype ⁻¹' (T:Set (Equiv.Perm I))
    exact (Set.Finite.mem_toFinset _).mp hg
  have card : log (Nat.card K) ≤ P^5 :=
    (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr K.card_le_card_group)).trans size
  have mp : 1 ≤ m := by
    have p : 0 < log P := log_pos (by linarith)
    exact Nat.cast_pos.mp ((show 0 < 10^10*(32:ℝ)^J*log P by positivity).trans_le lo)
  have ne (g : K) (hg : g ≠ 1) : K.subtype g ≠ 1 :=
    fun eq => hg (K.subtype_injective (eq.trans (map_one K.subtype).symm))
  obtain ⟨a,d,est⟩ := weighted K.subtype w nn mass (fun g => inv g g.property)
  have moved (g : K) (hg : g ∈ ball F (P^20)) (nz : g ≠ 1) : 1/10 ≤ a.cost g :=
    (move _ (Tree.project K.subtype letters (by positivity) hg) (ne g nz)).trans (est g)
  have lim := tests F large lo small a (d.symm ▸ dim) moved Meter.square
    (fun b x y _ => b.encode x y)
  obtain ⟨x,hx,nz⟩ := short_tree F gen large card mp ms small lim
    (F:Set K) (Set.Subset.refl _) (Tree.nonzero gen non)
  refine ⟨K.subtype x, Tree.map_values K.subtype ?_ hx, ne _ nz⟩
  rintro _ ⟨b,hb,g,hg,rfl⟩
  exact ⟨K.subtype b, letters _ hb, K.subtype g, Tree.project K.subtype letters
    (by positivity) hg, by rw [map_mul,map_mul,map_inv]⟩

end BabaiDiameter.LogLog.Depth
