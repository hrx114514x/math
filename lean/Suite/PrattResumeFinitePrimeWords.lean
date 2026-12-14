import Suite.PrattResumeActualBlockDecompose
import Suite.PrattResumeAttachActual
import Suite.PrattResumeTinyPrimeContinuation

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1100000

def prattFinitePrimeWords (M q : ℕ) : Finset (List ℕ) :=
  (Finset.range (M+1)).biUnion (fun n=>prattPathWordSet (Finset.Icc 2 M) Nat.Prime n q)

def prattFiniteAttachments (b : ℝ) (h : ℕ→ℕ) (M q : ℕ) : Finset (List ℕ) :=
  (prattFinitePrimeWords M q).filter (prattAttachWord b h q)

theorem pratt_word_multiplier_le_endpoint (q : ℕ) (w : List ℕ) (hq : 0<q)
    (hw : ∀ m∈w, 2≤m) : ∀ m∈w,m≤readPrimePath q w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (List.mem_cons_self ..)
    have h₁ (m : ℕ) (hm : m∈w) := hw m (List.mem_cons_of_mem _ hm)
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · have H := primePath_doubling w (m*q+1) h₁
      calc
        m ≤ m*q := Nat.le_mul_of_pos_right _ hq
        _ ≤ m*q+1 := Nat.le_add_right _ _
        _ ≤ 2^w.length*(m*q+1) := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ _ := H
    · exact ih (a*q+1) (by omega) h₁ m hm

theorem pratt_finite_prime_words_mem (M q : ℕ) (w : List ℕ) (hq : 0<q)
    (hm : ∀ m∈w,2≤m) (hp : ∀ i≤w.length,(readPrimePath q (w.take i)).Prime)
    (hEnd : readPrimePath q w≤M) :
    w∈prattFinitePrimeWords M q := by
  have H := primePath_doubling w q hm
  have Hn : w.length≤M :=
    (Nat.lt_two_pow_self).le.trans ((Nat.le_mul_of_pos_right _ hq).trans (H.trans hEnd))
  apply Finset.mem_biUnion.mpr
  refine ⟨w.length,Finset.mem_range.mpr (by omega),?_⟩
  exact pratt_prime_prefix_words_mem _ q w
    (fun m hx=>Finset.mem_Icc.mpr ⟨hm m hx,(pratt_word_multiplier_le_endpoint q w hq hm m hx).trans hEnd⟩) hp

theorem pratt_finite_attachment_mem (b : ℝ) (h : ℕ→ℕ) (M q : ℕ) (G : ℕ→Prop)
    (hG : ∀ p,G p→p.Prime ∧ p≤M)
    (w : List ℕ) (hw : prattAttachWord b h q w ∧ prattGoodPath G q w) :
    w∈prattFiniteAttachments b h M q := by
  unfold prattFiniteAttachments
  exact Finset.mem_filter.mpr ⟨pratt_finite_prime_words_mem M q w hw.1.1.pos hw.2.1
    (fun i hi=>(hG _ (hw.2.2 i hi)).1) (hG _ (pratt_good_path_end hw.2)).2,hw.1⟩

#print axioms pratt_finite_attachment_mem
end
end Pratt
