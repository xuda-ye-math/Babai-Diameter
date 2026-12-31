import BabaiDiameter.LogLog.FrozenOrbitStep

/-! Read the final orbit from the labels on the original table. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN Real
open scoped Classical

variable {G I : Type} [Group G] {T : Finset G} {Z R t j m : ℕ}
  {C B H : Subgroup G} {l : G → ℝ}

theorem same_record {D : Type} (c : G → D) {z : G}
    (fixed : Subgroup.closure (diff T c) ≤ Subgroup.centralizer {z})
    {x y : G} (hx : x ∈ T) (hy : y ∈ T) (eq : c x = c y) :
    x*z*x⁻¹ = y*z*y⁻¹ := by
  have mem := fixed (Subgroup.subset_closure (show x⁻¹*y ∈ diff T c from ⟨x,hx,y,hy,eq,rfl⟩))
  have e := Subgroup.mem_centralizer_iff.mp mem z (Set.mem_singleton _)
  calc
    x*z*x⁻¹ = x*(z*(x⁻¹*y))*y⁻¹ := by simp [mul_assoc]
    _ = x*((x⁻¹*y)*z)*y⁻¹ := by rw [e]
    _ = y*z*y⁻¹ := by simp [mul_assoc]

theorem count_records {D : Type} [Fintype D] (adm : Admissible T) (c : G → D) {z : G}
    (fixed : Subgroup.closure (diff T c) ≤ Subgroup.centralizer {z}) :
    log ((T.image (fun g => g*z*g⁻¹)).card:ℝ) ≤ log (Fintype.card D) := by
  let S := T.image (fun g => g*z*g⁻¹)
  have rep (x : S) : ∃ g ∈ T, g*z*g⁻¹ = x.val := Finset.mem_image.mp x.property
  choose g hg eq using rep
  have inj : Function.Injective (fun x : S => c (g x)) := by
    intro x y h
    apply Subtype.ext
    rw [← eq x,← eq y]
    exact same_record c fixed (hg x) (hg y) h
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe] at bound
  have pos : 0 < S.card := Finset.card_pos.mpr
    ⟨_,Finset.mem_image.mpr ⟨1,adm.unit,rfl⟩⟩
  exact log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr bound)

theorem constant_labels (adm : Admissible T) :
    Subgroup.closure (diff T (fun _ => ())) = ⊤ := by
  apply top_unique
  rw [← adm.generates]
  apply Subgroup.closure_mono
  intro x hx
  exact ⟨1,adm.unit,x,hx,rfl,by simp⟩

theorem record_step {D E : Type} [Fintype D] [Fintype E] [Nonempty D] [Nonempty E]
    (le : log (Fintype.card E) ≤ 64*(log R)^2) :
    log (Fintype.card (D × E)) + 64*(j:ℝ)*(log R)^2 ≤
      log (Fintype.card D) + 64*((j+1:ℕ):ℝ)*(log R)^2 := by
  rw [Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_succ]
  linarith only [le]

end BabaiDiameter.LogLog.Frozen
