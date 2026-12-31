import BabaiDiameter.LogLog.FrozenOrbitKernel
import BabaiDiameter.LogLog.FrozenOrbitDerived

/-! Choose the common normal subgroup, or start from the invariant kernel
when the tests do not separate its elements. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real
open scoped Classical

variable {G I : Type} [Group G] {T : Finset G} {Z R t j m : ℕ}
  {C B H : Subgroup G} {l : G → ℝ}
attribute [local instance] additiveComm

theorem reach_le (large : 10^10 ≤ Z) (d : t ≤ Z) (bound : Z^190 ≤ m) :
    reach Z t ≤ (m:ℝ) := by
  unfold reach
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr d) (by positivity : 0 ≤ (Z:ℝ)^110)).trans
  rw [← pow_succ']
  exact (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Z by omega))
    (by decide : 110+1 ≤ 190)).trans (by exact_mod_cast bound)

theorem add_ne_iff (x : Additive B) : x ≠ 0 ↔ x.toMul.val ≠ 1 :=
  ⟨fun h e => h (Additive.toMul.injective (Subtype.ext e)),fun h e => h (e ▸ rfl)⟩

variable [C.Normal]

theorem kernel_short (p : Profile C l Z) (U : AddSubgroup (Additive C))
    (mem : ∀ x, x ∈ U ↔ ∀ ψ ∈ p.chars, ψ x = 0)
    (stable : ∀ g, ∀ x ∈ U, orbitAction C g x ∈ U) (no : ¬ p.Separates) :
    ∃ (B : Subgroup G) (_ : B ≤ C), Nontrivial B ∧ B.Normal ∧ Short B l Z := by
  let W := Subgroup.toAddSubgroup.symm U
  let B := W.map C.subtype
  have entry (x : G) : x ∈ B ↔ ∃ y ∈ U, y.toMul.val = x := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨Additive.ofMul y,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.toMul,hy,rfl⟩
  refine ⟨B,Subgroup.map_subtype_le W,B.nontrivial_iff_ne_bot.mpr ?_,⟨?_⟩,?_⟩
  · intro bot
    apply no
    intro y hy
    have hx := (entry y.toMul.val).mpr ⟨y,(mem y).mpr hy,rfl⟩
    rw [bot] at hx
    exact Additive.toMul.injective (Subtype.ext (Subgroup.mem_bot.mp hx))
  · intro x hx g
    obtain ⟨y,hy,rfl⟩ := (entry x).mp hx
    exact (entry _).mpr ⟨_,stable g⁻¹ y hy,by rw [orbitAction_value,inv_inv]⟩
  · intro x
    obtain ⟨y,hy,e⟩ := (entry _).mp x.toMul.property
    rw [← e]
    exact p.test y (fun ψ hψ => by rw [(mem y).mp hy ψ hψ,norm_zero]; norm_num)

theorem start [IsMulCommutative C] [Finite G] [Nontrivial C] (geom : Geometry (wordBalls T) l)
    (adm : Admissible T) (large : 10^10 ≤ Z) (size : log (Nat.card G) ≤ (Z:ℝ)) (d : t ≤ Z)
    (control : Layers.Controlled (wordBalls T) ((Z:ℝ)^20) C) :
    ∃ (p : Profile C l Z) (B : Subgroup G) (inc : B ≤ C),
      Nontrivial B ∧ B.Normal ∧ p.Ready inc t := by
  obtain ⟨W,eq,short⟩ := control
  obtain ⟨X,gen,hX⟩ := additive_generators eq
  have init (x : Additive C) (hx : x ∈ X) : l x.toMul.val ≤ (Z:ℝ)^20 :=
    (geom.mem _ _ (by positivity)).mp (short (hX x hx))
  obtain ⟨m,lo,stable,test⟩ := profile_kernel geom adm large size init
  let p : Profile C l Z := ⟨tests Z T (orbitAction C) X m,test⟩
  by_cases sep : p.Separates
  · refine ⟨p,C,le_rfl,inferInstance,inferInstance,.inr ⟨sep,X,gen,?_,?_⟩⟩
    · exact fun x hx => (init x hx).trans
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Z by omega)) (by decide))
    · intro x hx χ hc g hg
      exact mem_tests.mp hc x hx g ((geom.mem _ _ (Nat.cast_nonneg m)).mpr
        (hg.trans (reach_le large d lo)))
  · obtain ⟨B,inc,nt,normal,cost⟩ := kernel_short p _ (fun _ => mem_kernel) stable sep
    exact ⟨p,B,inc,nt,normal,.inl cost⟩

end BabaiDiameter.LogLog.Frozen
