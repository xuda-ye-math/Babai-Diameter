import BabaiDiameter.LogLog.QuantumOrderedLabels
import BabaiDiameter.Layers.Sparse
import Shared.Probability.Bernoulli

/-! Products selected by fair bits. At the first letter outside a subgroup,
fixing all later bits leaves at most one successful choice. Earlier letters
belong to the subgroup and do not affect membership. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {G : Type} [Group G]

def bitProducts : List G → Law G
  | [] => Law.pure 1
  | a::w => (bitProducts w).bind fun z => (coin (1/2)).map fun b => if b then a*z else z

theorem bitProducts_support {V : BallSystem G} {D : Subgroup G} {r : ℝ} (hr : 0 ≤ r)
    {w : List G} (letters : ∀ a ∈ w, a ∈ D ∧ a ∈ V.sets r) :
    ∀ g ∈ (bitProducts w).support, g ∈ D ∧ g ∈ V.sets (w.length * r) := by
  induction w with
  | nil =>
    intro g h
    rw [bitProducts,Law.support_pure,Finset.mem_singleton] at h
    rw [h]
    exact ⟨D.one_mem,V.one (by simp)⟩
  | cons a w ih =>
    intro g h
    obtain ⟨⟨d,b⟩,t⟩ := List.forall_mem_cons.mp letters
    rw [bitProducts] at h
    obtain ⟨z,hz,m⟩ := Law.mem_support_bind.mp h
    obtain ⟨e,_,rfl⟩ := Law.mem_support_map.mp m
    obtain ⟨j,s⟩ := ih t z hz
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
    cases e with
    | false => exact ⟨j,V.mono (le_add_of_nonneg_right hr) s⟩
    | true =>
      rw [add_comm]
      exact ⟨D.mul_mem d j,V.mul hr (by positivity) b s⟩

theorem bitProducts_escape (K : Subgroup G) (w : List G) (missing : ∃ a ∈ w, a ∉ K) :
    (bitProducts w).pr (fun z => z ∈ K) ≤ 1/2 := by
  classical
  induction w with
  | nil => simp at missing
  | cons a w ih =>
    rw [bitProducts,Law.pr_bind]
    by_cases ha : a ∈ K
    · have m : ∃ b ∈ w, b ∉ K := by
        obtain ⟨b,hb,nb⟩ := missing
        exact ⟨b,(List.mem_cons.mp hb).resolve_left (fun e => nb (e ▸ ha)),nb⟩
      apply le_trans _ (ih m)
      rw [Law.pr_eq]
      apply le_of_eq
      apply Law.ex_congr
      intro z
      rw [Law.pr_map,Law.pr_eq,ex_coin (by norm_num) (by norm_num)]
      simp only [Bool.false_eq_true,ite_false,ite_true,K.mul_mem_cancel_left ha]
      ring
    · apply Law.ex_le_const
      intro z
      rw [Law.pr_map,Law.pr_eq,ex_coin (by norm_num) (by norm_num)]
      have no : z ∈ K → a*z ∉ K := fun hz h => ha ((K.mul_mem_cancel_right hz).mp h)
      by_cases hz : z ∈ K
      · simp [hz,no hz]
        norm_num
      · by_cases t : a*z ∈ K <;> norm_num [hz,t]

theorem bitProducts_conjugated {D H : Subgroup G}
    (normal : H ≤ Subgroup.normalizer (D : Set G))
    {w : List G} (gen : Subgroup.closure {a | a ∈ w} = D) {g x : G}
    (hg : g ∈ H) (hx : x ∉ Subgroup.centralizer (D : Set G)) :
    (bitProducts w).pr (fun z => g*z*g⁻¹ ∈ Subgroup.centralizer ({x} : Set G)) ≤ 1/2 := by
  let K := (Subgroup.centralizer ({x} : Set G)).comap (MulAut.conj g).toMonoidHom
  apply bitProducts_escape K
  by_contra! all
  have le : D ≤ K := gen ▸ (Subgroup.closure_le K).mpr (fun a ha => all a ha)
  apply hx
  apply Subgroup.mem_centralizer_iff.mpr
  intro u hu
  have hn := normal (H.inv_mem hg)
  have hD := (Subgroup.mem_normalizer_iff.mp hn u).mp hu
  have test : g * (g⁻¹ * u * (g⁻¹)⁻¹) * g⁻¹ ∈ Subgroup.centralizer ({x} : Set G) :=
    le hD
  rw [inv_inv,← mul_assoc g,mul_inv_cancel_left,mul_inv_cancel_right] at test
  exact (Subgroup.mem_centralizer_singleton_iff.mp test).eq

end BabaiDiameter.LogLog.Quantum
