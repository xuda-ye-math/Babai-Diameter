import BabaiDiameter.LogLog.Residual

/-! Groups all of whose nonabelian simple sections have small order. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Subgroup Real
variable {G Q : Type*} [Group G] [Group Q] {B : ℝ} {H K D : Subgroup G}

def Small (B : ℝ) (H : Subgroup G) : Prop := residual B H = ⊥

theorem Small.subgroup (sm : Small B H) (le : K ≤ H) : Small B K :=
  bot_unique ((residual_mono B le).trans sm.le)

theorem simple_deep [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
    (h : B < log (Nat.card G : ℝ)) : Deep B (⊤ : Subgroup G) := by
  constructor
  · rw [← _root_.commutator_def]
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal (_root_.commutator G)).resolve_left
      (mt (commutator_eq_bot_iff G).mp na)
  intro N norm size
  let _ : N.Normal := normalizer_eq_top_iff.mp (top_unique norm)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with rfl|rfl
  · rw [relIndex_bot_left,Nat.card_congr (Subgroup.topEquiv (G:=G)).toEquiv] at size
    exact (h.not_ge size).elim
  · exact le_rfl

theorem Deep.greater (d : Deep B D) (ne : D ≠ ⊥) : B < log (Nat.card D : ℝ) := by
  by_contra! hn
  have bot : D ≤ Subgroup.normalizer ((⊥ : Subgroup G) : Set G) := by
    rw [normalizer_eq_top_iff.mpr inferInstance]
    exact le_top
  exact ne (bot_unique (d.large _ bot (by rwa [relIndex_bot_left])))

variable [Finite G]

theorem small_of_order (le : log (Nat.card H : ℝ) ≤ B) : Small B H := by
  by_contra bad
  have lt := (deep_residual B H).greater bad
  exact lt.not_ge ((log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Subgroup.card_le_of_le (residual_le B H)))).trans le)

theorem small_order (le : log (Nat.card G : ℝ) ≤ B) : Small B (⊤ : Subgroup G) :=
  small_of_order (by rwa [Nat.card_congr (Subgroup.topEquiv (G:=G)).toEquiv])

theorem Small.map [Finite Q] (sm : Small B H) (f : G →* Q) : Small B (H.map f) := by
  unfold Small at *
  rw [← residual_map,sm,Subgroup.map_bot]

theorem small_map [Finite Q] (f : G →* Q) (inj : Function.Injective f) :
    Small B (H.map f) ↔ Small B H := by
  unfold Small
  rw [← residual_map,map_eq_bot_iff_of_injective _ inj]

theorem residual_subtype (B : ℝ) (H : Subgroup G) :
    (residual B (⊤ : Subgroup H)).map H.subtype = residual B H := by
  rw [residual_map,Subgroup.map_top,range_subtype]

theorem small_top : Small B (⊤ : Subgroup H) ↔ Small B H := by
  rw [← small_map H.subtype H.subtype_injective,Subgroup.map_top,range_subtype]

theorem Small.onto [Finite Q] (h : Small B (⊤ : Subgroup G)) (f : G →* Q)
    (e : Function.Surjective f) : Small B (⊤ : Subgroup Q) :=
  map_top_of_surjective f e ▸ h.map f

theorem small_iff_ker [Finite Q] (H : Subgroup G) (f : G →* Q) :
    Small B (H.map f) ↔ residual B H ≤ f.ker := by
  unfold Small
  rw [← residual_map,Subgroup.map_eq_bot_iff]

theorem small_quotient (N : Subgroup G) [N.Normal] :
    Small B (⊤ : Subgroup (G ⧸ N)) ↔ residual B ⊤ ≤ N := by
  have h := small_iff_ker (B:=B) ⊤ (QuotientGroup.mk' N)
  rwa [map_top_of_surjective _ (QuotientGroup.mk'_surjective N),QuotientGroup.ker_mk'] at h

theorem residual_normalizer (B : ℝ) (H : Subgroup G) :
    Subgroup.normalizer (H:Set G) ≤ Subgroup.normalizer (residual B H : Set G) := by
  intro g hg
  rw [mem_normalizer_iff_map_conj_eq] at hg ⊢
  rw [residual_map,hg]

instance residual_characteristic (B : ℝ) : (residual B (⊤ : Subgroup G)).Characteristic := by
  apply characteristic_iff_map_eq.mpr
  intro e
  rw [residual_map,map_top_of_surjective _ e.surjective]

theorem residual_quotient (B : ℝ) :
    Small B (⊤ : Subgroup (G ⧸ residual B (⊤ : Subgroup G))) :=
  (small_quotient _).mpr le_rfl

theorem small_extension (f : G →* Q) [Finite Q]
    (sm : Small B (H.map f)) (k : Small B (H ⊓ f.ker)) : Small B H := by
  have sub := le_inf (residual_le B H) ((small_iff_ker H f).mp sm)
  exact bot_unique (((deep_residual B H).le sub).trans k.le)

end BabaiDiameter.LogLog
