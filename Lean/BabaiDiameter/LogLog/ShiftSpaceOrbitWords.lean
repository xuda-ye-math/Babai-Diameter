import BabaiDiameter.LogLog.ShiftSpace

/-! Short representatives for commuting images of the free group. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Orbit
open ShiftSpace Finset

variable {I J G : Type} [Fintype J] [Group G]

noncomputable def word (v : J → G) (c : J → ℕ) :=
  ((univ : Finset J).toList.map fun i => v i ^ c i).prod

theorem map_word {A : Type} [CommMonoid A] (q : G →* A) (v : J → G) (c : J → ℕ) :
    q (word v c) = ∏ i, q (v i) ^ c i := by
  classical
  rw [word, map_list_prod, List.map_map, ← List.prod_toFinset _ (nodup_toList _),
    toList_toFinset]
  exact prod_congr rfl fun i _ => map_pow q _ _

variable [Fintype I] [DecidableEq I]

theorem word_length {m : ℕ} (c : I → ℕ) (bound : ∀ i, c i ≤ m) :
    len (word FreeGroup.of c) ≤ Fintype.card I * m := by
  have h (l : List I) :
      len (l.map fun i => FreeGroup.of i ^ c i).prod ≤ l.length * m := by
    induction l with
    | nil =>
      change len (1 : FreeGroup I) ≤ 0 * m
      rw [len_one, zero_mul]
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul, add_comm]
      apply (len_mul _ _).trans
      rw [len, FreeGroup.toWord_of_pow, List.length_replicate]
      exact Nat.add_le_add (bound i) ih
  simpa only [word, length_toList, card_univ] using h univ.toList

theorem powers {A : Type} [CommMonoid A] (q : FreeGroup I →* A)
    {m : ℕ} (mp : 0 < m) (h : ∀ g, q g ^ m = 1) (g : FreeGroup I) :
    ∃ c : I → ℕ, q g = ∏ i, q (FreeGroup.of i) ^ c i := by
  have single (x : I) (k : ℕ) :
      (∏ i, q (FreeGroup.of i) ^ (if x = i then k else 0)) = q (FreeGroup.of x) ^ k := by
    simp only [pow_ite, pow_zero, Fintype.prod_ite_eq]
  induction g using FreeGroup.induction_on with
  | one => exact ⟨fun _ => 0, by simp⟩
  | of x => exact ⟨fun i => if x = i then 1 else 0, by rw [single, pow_one]⟩
  | inv_of x _ =>
    refine ⟨fun i => if x = i then m - 1 else 0, ?_⟩
    rw [single]
    have t : q (FreeGroup.of x) * q (FreeGroup.of x) ^ (m - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel mp, h]
    calc
      _ = q (FreeGroup.of x)⁻¹ * (q (FreeGroup.of x) * q (FreeGroup.of x) ^ (m - 1)) := by
        rw [t, mul_one]
      _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  | mul x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨fun i => a i + b i, ?_⟩
    simp_rw [map_mul, ha, hb, pow_add, prod_mul_distrib]

theorem compress {A : Type} [Monoid A] (q : FreeGroup I →* A)
    (comm : ∀ g k, Commute (q g) (q k)) {m : ℕ} (mp : 0 < m)
    (h : ∀ g, q g ^ m = 1) (g : FreeGroup I) :
    ∃ u : FreeGroup I, len u ≤ Fintype.card I * m ∧ q u = q g := by
  let : CommMonoid (MonoidHom.mrange q) := ⟨by
    rintro ⟨_, ⟨x, rfl⟩⟩ ⟨_, ⟨y, rfl⟩⟩
    exact Subtype.ext (comm x y).eq⟩
  have law (g : FreeGroup I) : q.mrangeRestrict g ^ m = 1 := Subtype.ext (h g)
  obtain ⟨c, hc⟩ := powers q.mrangeRestrict mp law g
  let u := word FreeGroup.of (fun i => c i % m)
  have eq : q.mrangeRestrict u = q.mrangeRestrict g := by
    rw [hc, show u = word FreeGroup.of (fun i => c i % m) from rfl, map_word]
    exact prod_congr rfl fun i _ => (pow_eq_pow_mod _ (law _)).symm
  exact ⟨u, word_length _ (fun i => (Nat.mod_lt (c i) mp).le), congrArg Subtype.val eq⟩

end BabaiDiameter.LogLog.Orbit
