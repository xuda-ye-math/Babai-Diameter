import BabaiDiameter.LowDegree.Faithful
import BabaiDiameter.LowDegree.Index
import BabaiDiameter.LowDegree.Frequent
import BabaiDiameter.Escape.Simultaneous
import BabaiDiameter.Motion.Phase
import BabaiDiameter.Motion.Rotation
import BabaiDiameter.Balance.Sample
import BabaiDiameter.Motion.Return
import BabaiDiameter.Conclusion.Rescale

/-! Small matrix covers suffice for both movement and the conjugacy class estimate. -/
set_option autoImplicit false
namespace BabaiDiameter.LowDegree
open Module OrbitSize Submodule ClassSize
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G H K I : Type*} [Group G] [Group H] [Field K] [Fintype I] [DecidableEq I]
  {π : H →* G} {ρ : H →* Matrix I I K} {x z : G} {m r : ℕ}

open Escape
def limit : ℕ := 2^49

def Bounded (G : Type u) [Group G] : Prop :=
  ∃ (H K I : Type) (_ : Group H) (_ : Field K) (_ : Fintype I) (_ : DecidableEq I)
    (_ : Nonempty I) (π : H →* G) (ρ : H →* Matrix I I K),
    Fintype.card I ≤ limit ∧ Function.Surjective π ∧ π.ker ≤ Subgroup.center H ∧
      ρ.ker ≤ π.ker

theorem Bounded.transfer {G' : Type*} [Group G'] (e : G ≃* G') (h : Bounded G) :
    Bounded G' := by
  obtain ⟨H,K,I,gh,fk,ti,di,ni,p,a,le,s,c,k⟩ := h
  have eq : (e.toMonoidHom.comp p).ker = p.ker := by
    ext x
    simp only [MonoidHom.mem_ker,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
      EmbeddingLike.map_eq_one_iff]
  exact ⟨H,K,I,gh,fk,ti,di,ni,e.toMonoidHom.comp p,a,le,e.surjective.comp s,
    eq.le.trans c,k.trans eq.ge⟩

variable [Fintype G] [IsSimpleGroup G] (a : Bounded G) (na : ¬ IsMulCommutative G)
include a na

theorem Bounded.consequences :
    Frequent G ∧ (∀ x : G, x ≠ 1 → LargeClass x) := by
  obtain ⟨H,K,I,gh,fk,ti,di,ni,p,b,le,s,c,k⟩ := a
  have bound : ((2*Fintype.card I^2:ℕ):ℝ) ≤ 2^100 := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le 2)).trans
      (by decide : 2*limit^2 ≤ 2^100)
  exact ⟨fun z nz => ⟨unif G,fun _ nx =>
    (tests na s c k nz).hit (bound.trans (by norm_num)) nx⟩,
    fun _ nz => (tests na s c k nz).large bound⟩

omit [Fintype G] in
theorem Bounded.linear :
    ∃ (K : Type) (_ : Field K) (n : ℕ) (_ : NeZero n) (σ : G →* Matrix (Fin n) (Fin n) K),
      n ≤ limit^2 ∧ Function.Injective σ := by
  obtain ⟨H,K,I,gh,fk,ti,di,ni,p,b,le,s,c,k⟩ := a
  let e := (QuotientGroup.quotientKerEquivOfSurjective p s).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (center na s c))
  exact ⟨K,fk,_,⟨(positive_dim b).ne'⟩,(linearQuotient b).comp e.toMonoidHom,
    (dim_bound b).trans (Nat.pow_le_pow_left le 2),(faithful na s c k).comp e.injective⟩

end BabaiDiameter.LowDegree
