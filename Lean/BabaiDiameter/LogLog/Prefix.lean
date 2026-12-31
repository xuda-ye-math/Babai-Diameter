import BabaiDiameter.LogLog.Accounts

/-! Extract a finite array of charged transitions from any reachable
prefix, without making a query at the last state. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
variable {s : Scales} {cut : Cutoff s.a.A s.P} {m n : ℕ}

namespace Bill
variable (B : Bill s)

def run (cut : Cutoff s.a.A s.P) (m : ℕ) : Process (Stage s) where
  read x := x.read cut
  start := Stage.first cut
  U := s.U
  P := s.P
  next x y a := x.Move cut m y a ∧ (a = 0 ∨ (x.f.Strict y.f ∧ B x.f y.f a))

def Record (f : Frame s) (a : ℝ) : Prop :=
  ∃ (k : ℕ) (p q : Fin k → Frame s) (c : Fin k → ℝ), Ordered p q ∧
    (∀ i, f.H ≤ (q i).H ∧ (p i).Strict (q i) ∧ B (p i) (q i) (c i)) ∧
    ∑ i, c i = a

variable {B} {f g : Frame s} {a b : ℝ}

theorem Record.descend (h : Record B f a) (sub : g.H ≤ f.H) : Record B g a := by
  obtain ⟨k,p,q,c,o,w,e⟩ := h
  exact ⟨k,p,q,c,o,fun i => ⟨sub.trans (w i).1,(w i).2⟩,e⟩

theorem Record.more (h : Record B f a) (sub : g.H ≤ f.H) (st : f.Strict g)
    (pay : B f g b) : Record B g (a+b) := by
  obtain ⟨k,p,q,c,o,w,e⟩ := h
  refine ⟨k+1,Fin.snoc p f,Fin.snoc q g,Fin.snoc c b,?_,?_,?_⟩
  · intro i j
    induction i using Fin.lastCases
    · exact fun ij => False.elim ((Fin.le_last j).not_gt ij)
    · rename_i i
      induction j using Fin.lastCases
      · simp only [Fin.snoc_last,Fin.snoc_castSucc]
        exact fun _ => (w i).1
      · simp only [Fin.snoc_castSucc]
        exact fun ij => o _ _ ij
  · intro i
    induction i using Fin.lastCases
    · simpa only [Fin.snoc_last] using
        (show g.H ≤ g.H ∧ f.Strict g ∧ B f g b from ⟨le_rfl,st,pay⟩)
    · rename_i i
      simp only [Fin.snoc_castSucc]
      exact ⟨sub.trans (w i).1,(w i).2⟩
  · simp only [Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,e]

theorem extract {x : Stage s} (p : (B.run cut m).Prefix n x a) : Record B x.f a := by
  induction p with
  | nil => exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,by simp⟩
  | snoc _ _ move ih =>
    obtain ⟨h,q⟩ := move
    rcases q with rfl|⟨st,c⟩
    · rw [add_zero]
      exact ih.descend h.below.sub
    · exact ih.more h.below.sub st c

theorem Record.total {K : ℝ} (r : B.Record f a) (chains : s.Chains m)
    (est : B.Bounded m K) : a ≤ K := by
  obtain ⟨k,p,q,c,o,w,rfl⟩ := r
  exact est (o.limit chains fun i => (w i).2.1) p q c o (fun i => (w i).2.2)

def Resolve (B : Bill s) (cut : Cutoff s.a.A s.P) (m : ℕ) (x : Stage s) : Prop :=
  ∃ y a, (B.run cut m).next x y a

theorem free {x : Stage s} (h : x.Free cut m) : Resolve B cut m x := by
  obtain ⟨y,s,d,a⟩ := h
  exact ⟨y,0,⟨s,d,a⟩,.inl rfl⟩

theorem paid {x y : Stage s} (below : y.f.Below x.f) (drift : y.δ cut ≤ x.δ cut + x.r*s.U)
    (t : y.r ≤ x.r*(s.R:ℝ)^1201) (st : x.f.Strict y.f) (cost : B x.f y.f (x.charge y)) :
    Resolve B cut m x :=
  ⟨y,x.charge y,⟨below,drift,.strict t⟩,.inr ⟨st,cost⟩⟩

theorem eliminate (chains : s.Chains m) (size : Real.log m ≤ 2*s.ℓ) (ex : Exclusion s)
    (budget : B.Bounded m (s.q*s.W)) (cut : Cutoff s.a.A s.P)
    (advance : ∀ x : Stage s, x.Stalled cut m → Resolve B cut m x) : False := by
  have w := (Stage.first cut).f.w_bound chains
  have pos : 0 < m := (Nat.zero_le _).trans_lt w
  refine s.impossible (B.run cut m) rfl rfl (Nat.cast_pos.mpr pos) size rfl (Stage.first_δ cut)
    (max_le (Nat.cast_le.mpr w.le) (Nat.one_le_cast.mpr pos))
    (fun x => x.read_size cut) ?_ ?_ ?_ ?_
  · exact fun _ _ _ h => ⟨h.1.width,h.1.drift,h.1.act⟩
  · exact fun _ _ _ h => (extract h).total chains budget
  · exact fun x ready => x.floor cut ready (ex x.f)
  intro x ready
  by_cases e : x.Free cut m
  · exact free e
  exact advance x ⟨ready,le_of_not_gt (fun small => e (Stage.enlarge ready ex small)),e⟩

end Bill
end BabaiDiameter.LogLog
