import Suite.FranklV22YZExteriorS4ConditionalTC

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre
open scoped BigOperators
open Classical
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {Ω A B J : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq J]

theorem finite_chain_of_recoverable_prefixes (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (n : ℕ) (a : ℕ→Ω→A) (b : ℕ→Ω→B)
    (E : ∀ i<n,∃ f : A×B→A,a (i+1)=f ∘ pair (a i) (b i))
    (D : ∀ i<n,∃ g : A→A×B,pair (a i) (b i)=g ∘ a (i+1)) :
    (∑ i∈range n,hc p (b i) (a i))=hObs p (a n)-hObs p (a 0) := by
  trans (∑ i∈range n,(hObs p (a (i+1))-hObs p (a i)))
  · apply sum_congr rfl
    intro i I
    unfold FranklV22YZReceiptFuture.cond
    rw [det_relabel_equal p p0 _ _ (E i (mem_range.mp I)) (D i (mem_range.mp I))]
  let f := fun i=>hObs p (a i)
  change (∑ i∈range n,(f (i+1)-f i))=f n-f 0
  clear E D
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

noncomputable def comparisonGain (p : Ω→ℝ) (a : ℕ→Ω→J→A) (b : ℕ→Ω→J→B)
    (i : ℕ) (j : J) :=
  hc p (fun z=>b i z j) (fun z=>a i z j)-hc p (fun z=>b i z j) (a i)

/-- Exact global telescoping identity for the sum of full-vs-own predecessor
information gains. No conditional independence of next bits is assumed:
their full-history TC remains an explicit nonnegative correction. -/
theorem actual_sum_gain_chain (p : Ω→ℝ) (p0 : ∀ z,0≤p z)
    (n : ℕ) (a : ℕ→Ω→J→A) (b : ℕ→Ω→J→B)
    (E : ∀ i<n,∀ j,∃ f : A×B→A,(fun z=>a (i+1) z j)=f ∘ pair (fun z=>a i z j) (fun z=>b i z j))
    (D : ∀ i<n,∀ j,∃ g : A→A×B,pair (fun z=>a i z j) (fun z=>b i z j)=g ∘ (fun z=>a (i+1) z j)) :
    (∑ i∈range n,∑ j,comparisonGain p a b i j) =
      (∑ j,(hObs p (fun z=>a n z j)-hObs p (fun z=>a 0 z j)))-
        (hObs p (a n)-hObs p (a 0))-
        ∑ i∈range n,conditionalTC p (b i) (a i) := by
  classical
  have EE (i : ℕ) (I : i<n) : ∃ f : (J→A)×(J→B)→(J→A),a (i+1)=f ∘ pair (a i) (b i) := by
    choose f hf using E i I
    refine ⟨fun w j=>f j (w.1 j,w.2 j),?_⟩
    funext z j
    exact congrFun (hf j) z
  have DD (i : ℕ) (I : i<n) : ∃ g : (J→A)→(J→A)×(J→B),pair (a i) (b i)=g ∘ a (i+1) := by
    choose g hg using D i I
    refine ⟨fun w=>(fun j=>(g j (w j)).1,fun j=>(g j (w j)).2),?_⟩
    funext z
    apply Prod.ext <;> funext j
    · exact congrArg Prod.fst (congrFun (hg j) z)
    · exact congrArg Prod.snd (congrFun (hg j) z)
  have own (j : J) := finite_chain_of_recoverable_prefixes p p0 n
    (fun i z=>a i z j) (fun i z=>b i z j) (fun i I=>E i I j) (fun i I=>D i I j)
  have all := finite_chain_of_recoverable_prefixes p p0 n a b EE DD
  have T (i : ℕ) : (∑ j,hc p (fun z=>b i z j) (a i))=
      hc p (b i) (a i)+conditionalTC p (b i) (a i) := by
    unfold conditionalTC
    ring
  unfold comparisonGain
  simp_rw [sum_sub_distrib,T]
  rw [sum_add_distrib,all,sum_comm]
  simp_rw [own,sum_sub_distrib]
  ring

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_sum_gain_chain
