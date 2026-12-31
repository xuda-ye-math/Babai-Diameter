import BabaiDiameter.LogLog.PackingPhaseNear

/-! Products of central commutators give approximate phases for ordered subwords. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.PhaseRows
open Matrix Real Finset HS
open scoped Classical commutatorElement ComplexOrder

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {U : G →* Matrix I I ℂ} {S Q : Matrix I I ℂ} {k : ℝ} {a b : G} {z : ℂ}
variable {A : Type}

theorem twist_eq {c : G} (uni : ∀ g, U g ∈ unitaryGroup I ℂ)
    (eq : a*b = b*a*c) :
    twist U S a b z = (U c*S-z • S).frobeniusNorm := by
  unfold twist
  rw [← Matrix.mul_assoc,← map_mul,eq,map_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (U b),← map_mul,← Matrix.mul_smul,← Matrix.mul_sub,isometry (uni _)]

namespace Model
variable (h : Model U S Q k)
include h

theorem mul (a b : G) : move U S (a*b) ≤ move U S a + move U S b := by
  unfold move
  rw [map_mul,Matrix.mul_assoc,← Matrix.mul_assoc S]
  apply (frobeniusNorm_sub_le_add_sub _ (U a*S*U b) _).trans
  rw [add_comm _ (U b*S-S*U b).frobeniusNorm,← Matrix.sub_mul (U a*S),
    frobeniusNorm_mul_coisometry _ (show U b*(U b)ᴴ = 1 from (h.uni b).2),
    Matrix.mul_assoc,← Matrix.mul_sub,isometry (h.uni a)]

theorem inv (a : G) : move U S a⁻¹ = move U S a := by
  unfold move
  have l : U a*U a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have r : U a⁻¹*U a = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  rw [← isometry (h.uni a) (U a⁻¹*S-S*U a⁻¹),
    ← frobeniusNorm_mul_coisometry _ (show U a*(U a)ᴴ=1 from (h.uni a).2),
    Matrix.mul_sub,← Matrix.mul_assoc _ (U a⁻¹),l,Matrix.one_mul,
    Matrix.sub_mul,Matrix.mul_assoc (U a) (S*U a⁻¹),Matrix.mul_assoc S,r,Matrix.mul_one,
    frobeniusNorm_sub_comm]

theorem conjugate (ha : move U S a ≤ noise k) (hb : move U S b ≤ noise k) :
    move U S (a*b*a⁻¹) ≤ (gap k)^2 := by
  have sub := h.mul (a*b) a⁻¹
  rw [h.inv] at sub
  apply le_trans _ (enough h.big (n := 3) (by linarith only [base h.big]))
  linarith only [sub,h.mul a b,ha,hb]

theorem cost (x : A → G) (small : ∀ i, move U S (x i) ≤ noise k) (l : List A) :
    move U S (l.map x).prod ≤ l.length*noise k := by
  induction l with
  | nil => simp [move]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (h.mul _ _).trans (add_le_add (small i) ih)

theorem phase_cost (c : A → G) (p : A → ℂ) (unit : ∀ i, ‖p i‖ = 1)
    (err : ∀ i, (U (c i)*S-p i • S).frobeniusNorm ≤ noise k) (l : List A) :
    (U (l.map c).prod*S-(l.map p).prod • S).frobeniusNorm ≤ l.length*noise k := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have one : ‖(l.map p).prod‖ = 1 := by
      clear ih
      induction l with
      | nil => simp
      | cons j l ih' => simp [unit,ih']
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,List.length_cons,
      Nat.cast_succ,add_mul,one_mul,map_mul,Matrix.mul_assoc]
    apply (frobeniusNorm_sub_le_add_sub _ (U (c i)*((l.map p).prod • S)) _).trans
    rw [← Matrix.mul_sub,isometry (h.uni _),Matrix.mul_smul,mul_comm (p i),
      mul_smul,← smul_sub,frobeniusNorm_smul,one,one_mul]
    exact add_le_add ih (err i)

end Model

theorem push_word (x c : A → G) (eq : ∀ i, x i*b = b*x i*c i)
    (central : ∀ i j, Commute (c i) (x j)) (l : List A) :
    (l.map x).prod*b = b*(l.map x).prod*(l.map c).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have com := Commute.list_prod_right (l.map x) (c i) (by
      intro y hy
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact central _ _)
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,mul_assoc,ih,
      ← mul_assoc,← mul_assoc,eq,mul_assoc (b*x i),com.eq]
    simp only [mul_assoc]

theorem Model.subset [Fintype A] (h : Model U S Q k) (ac : (Fintype.card A:ℝ) ≤ k)
    (x c : A → G) (p : A → ℂ)
    (cheap : move U S b ≤ (gap k)^2) (eq : ∀ i, x i*b = b*x i*c i)
    (central : ∀ i j, Commute (c i) (x j)) (unit : ∀ i, ‖p i‖ = 1)
    (err : ∀ i, (U (c i)*S-p i • S).frobeniusNorm ≤ noise k) (F : Finset A) :
    Seen U S k (F.toList.map x).prod b (∏ i ∈ F, p i) := by
  refine ⟨by simp [norm_prod,unit],cheap,?_⟩
  rw [← prod_map_toList,twist_eq h.uni (push_word _ _ eq central F.toList)]
  apply (h.phase_cost _ _ unit err _).trans
  rw [length_toList]
  exact enough h.big ((Nat.cast_le.mpr (card_le_univ F)).trans
    (ac.trans (by linarith only [base h.big])))

theorem rearrange {c : G} (eq : c = ⁅a,b⁆) (l : Commute c a) (r : Commute c b) :
    a*b = b*a*c := by
  rw [← (r.mul_right l).eq,eq,commutatorElement_def]
  group

theorem pull {x y c : G} (eq : c = ⁅y*x*y⁻¹,b⁆) (com : Commute c y) :
    c = ⁅x,y⁻¹*b*y⁆ := by
  calc
    _ = y⁻¹*c*y := by rw [← com.inv_right.eq, mul_assoc, inv_mul_cancel,mul_one]
    _ = _ := by rw [eq,commutatorElement_def,commutatorElement_def]; group

end BabaiDiameter.LogLog.Packing.PhaseRows
