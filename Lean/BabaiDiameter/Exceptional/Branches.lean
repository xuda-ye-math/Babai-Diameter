import BabaiDiameter.Uniform.Lie

/-! Ten exceptional families and a separate bound for the single Tits candidate. -/
set_option autoImplicit false
namespace BabaiDiameter.Exceptional
open FactorAction BabaiDiameter.Uniform
variable {G K : Type} [Group G] [Field K] {n d p f q : ℕ}

open TauCeti

def Member (i : LieTypeIndex) : Prop :=
  ∀ v : i.Valid, ∀ [Fintype (ValidLieTypeIndex.Group ⟨i,v⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨i,v⟩)],
    ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨i,v⟩) →
    Bounds (ValidLieTypeIndex.Group ⟨i,v⟩) 71424 7

structure Families : Prop where
  e6 : ∀ q, Member (.E6 q)
  e7 : ∀ q, Member (.E7 q)
  e8 : ∀ q, Member (.E8 q)
  f4 : ∀ q, Member (.F4 q)
  g2 : ∀ q, Member (.G2 q)
  twistedE6 : ∀ q, Member (.twistedE6 q)
  triality : ∀ q, Member (.trialityD4 q)
  suzuki : ∀ a, Member (.suzuki a)
  reeG2 : ∀ a, Member (.reeG2 a)
  reeF4 : ∀ a, Member (.reeF4 a)

def tits : ValidLieTypeIndex := ⟨.tits,by decide⟩

noncomputable def constant : ℝ := max 71424 (4 * (Nat.card tits.Group:ℝ))
noncomputable def exponent : ℕ := max 7 (inn tits.Group).index

theorem enlarge [Finite G] (b : Bounds G 71424 7) : Bounds G constant exponent :=
  b.mono (le_max_left ..) (le_max_left ..)

theorem classical [Finite G] (b : Bounds G 2592 7) : Bounds G constant exponent :=
  b.mono (le_max_of_le_left (by norm_num)) (le_max_left ..)

theorem tits_case (finite : Finite tits.Group) : Bounds tits.Group constant exponent :=
  by
    let : Finite tits.Group := finite
    exact fixed (le_max_right ..) (le_max_right ..)

end BabaiDiameter.Exceptional
