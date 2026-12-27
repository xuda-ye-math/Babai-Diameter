import BabaiDiameter.OrbitSize.Spanning
import BabaiDiameter.ClassSize.Cover

/-! Selecting a set of conjugates that detects every failure to commute upstairs. -/
set_option autoImplicit false
namespace BabaiDiameter.LowDegree
open Module OrbitSize Submodule ClassSize
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G H K I : Type*} [Group G] [Group H] [Field K] [Fintype I] [DecidableEq I]
  {π : H →* G} {ρ : H →* Matrix I I K} {x z : G} {m r : ℕ}

theorem span_test (ρ : H →* Matrix I I K) (z : H) :
    ∃ m ≤ Fintype.card I ^ 2, ∃ f : Fin m → H,
      ∀ x : H, (∀ i, Commute (ρ x) (ρ (MulAut.conj (f i) z))) →
      ∀ g : H, Commute (ρ x) (ρ (MulAut.conj g z)) := by
  let w := fun g : H => ρ (MulAut.conj g z)
  obtain ⟨m,le,f,eq⟩ := spanning (K:=K) w
  rw [Module.finrank_matrix,Module.finrank_self,mul_one,← sq] at le
  refine ⟨m,le,f,fun x hx g => ?_⟩
  have mem : w g ∈ span K (Set.range (w ∘ f)) := by
    rw [eq]
    exact subset_span (Set.mem_range_self _)
  change ρ x * w g = w g * ρ x
  generalize w g = y at mem ⊢
  induction mem using span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact hx i
  | zero => simp
  | add A B _ _ a b => rw [Matrix.mul_add,Matrix.add_mul,a,b]
  | smul c A _ a => rw [Matrix.mul_smul,Matrix.smul_mul,a]

theorem projected {x y : H} (ker : ρ.ker ≤ π.ker) (c : Commute (ρ x) (ρ y)) :
    Commute (π x) (π y) := by
  have e : x*y*(y*x)⁻¹ ∈ ρ.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,c.eq,← map_mul,← map_mul,mul_inv_cancel,map_one]
  have eq := MonoidHom.mem_ker.mp (ker e)
  rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul] at eq
  exact eq

end BabaiDiameter.LowDegree
