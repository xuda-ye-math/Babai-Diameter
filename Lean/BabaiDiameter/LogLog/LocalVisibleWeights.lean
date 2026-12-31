import BabaiDiameter.LogLog.WeightedCentral
import BabaiDiameter.Detection.Subproduct
import BabaiDiameter.Detection.Subgroup

/-! Reindexing the weights after the two successive restrictions to invisible
coordinates. Each original coordinate occurs in exactly one of the three sums. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.LocalVisible
open Real Detection
open scoped Classical
variable {ι : Type} [Finite ι]

theorem restrict_weight (T : ι → Type) (A : Set ι) :
    weightSum (fun i : A => T i) Set.univ = weightSum T A := by
  let : Fintype A := Fintype.ofFinite _
  rw [weightSum,Set.Finite.toFinset_univ,weightSum]
  symm
  exact Finset.sum_subtype (p:=fun i => i ∈ A) _ (fun _ => (Set.toFinite A).mem_toFinset) _

theorem split_weight (T : ι → Type) (A : Set ι) :
    weightSum T Set.univ = weightSum (fun i : (Aᶜ : Set ι) => T i) Set.univ +
      weightSum (fun i : A => T i) Set.univ := by
  let : Fintype ι := Fintype.ofFinite _
  rw [restrict_weight,restrict_weight,weightSum,Set.Finite.toFinset_univ,weightSum,weightSum]
  have eq : (Set.toFinite (Aᶜ : Set ι)).toFinset = (Set.toFinite A).toFinsetᶜ := by
    ext
    simp
  rw [eq,Finset.sum_compl_add_sum]

theorem nested_weight (T : ι → Type) {A : Set ι} (B : Set A) :
    weightSum (fun i : B => T i.val) Set.univ = weightSum T (nested B) := by
  rw [restrict_weight (fun i : A => T i),weightSum,weightSum]
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    exact (Set.toFinite _).mem_toFinset.mpr ⟨i,(Set.toFinite _).mem_toFinset.mp hi,rfl⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := (Set.toFinite _).mem_toFinset.mp hi
    exact ⟨j,(Set.toFinite _).mem_toFinset.mpr hj,rfl⟩
  · exact fun _ _ => rfl

theorem three_weights (T : ι → Type) (A : Set ι) (B : Set A) :
    weightSum T Set.univ =
      weightSum (fun i : (Aᶜ : Set ι) => T i) Set.univ +
      (weightSum (fun i : (Bᶜ : Set A) => T i.val) Set.univ + weightSum T (nested B)) := by
  rw [split_weight T A,split_weight (fun i : A => T i) B,nested_weight T B]

omit [Finite ι] in
theorem weaken {L : Type} [Group L] {H : Subgroup L} {T : ι → Type} [∀ i, Group (T i)]
    {m : ℕ} {p q : L → Prop} (v : Visible T H m p) (h : ∀ u, p u → q u) : Visible T H m q := by
  obtain ⟨δ,s,e,a⟩ := v.data
  refine ⟨δ,s,e,fun i => ?_⟩
  obtain ⟨u,hu,t⟩ := a i
  exact ⟨u,hu,h u.val t⟩

end BabaiDiameter.LogLog.LocalVisible
