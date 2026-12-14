import Suite.PrattResumeEulerLateStripeSeed

namespace Pratt
open Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Word and genuine predecessor-chain versions of the source seed
are equivalent, with the exact root, endpoint, and depth preserved. -/
theorem pratt_late_chain_word_equiv (q p d : ℕ) (hp : p.Prime) :
    PrimeChain q p d ↔ ∃ w : List ℕ, w.length=d ∧ cutoffPrimeWord 2 q w ∧ readPrimePath q w=p := by
  constructor
  · intro H
    induction H with
    | empty p =>
      exact ⟨[],rfl,⟨by simp,fun _ _=>by simpa [readPrimePath] using (show 2≤p ∧ p.Prime from ⟨hp.two_le,hp⟩)⟩,rfl⟩
    | @descend q r p d hqr htail ih =>
      obtain ⟨w,hW,hC,hP⟩ := ih hp
      have hr : r.Prime := (hC.2 0 (Nat.zero_le _)).2
      obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hqr
      obtain ⟨m,hm⟩ := hd
      have hr2 := hr.two_le
      have hm0 : 0<m := by
        apply Nat.pos_of_ne_zero
        intro he
        simp [he] at hm
        omega
      have hrEq : m*q+1=r := by rw [Nat.mul_comm]; omega
      refine ⟨m::w,by simp [hW],⟨?_,?_⟩,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hm0
        · exact hC.1 _ ha
      · intro i hi
        cases i with
        | zero => exact ⟨hq.two_le,hq⟩
        | succ i =>
          change i+1≤w.length+1 at hi
          simpa only [List.take_succ_cons,readPrimePath,hrEq] using hC.2 i (by omega)
      · change readPrimePath (m*q+1) w=p
        rwa [hrEq]
  · rintro ⟨w,hLen,hC,hRead⟩
    subst d
    subst p
    clear hp
    induction w generalizing q with
    | nil => exact PrimeChain.empty q
    | cons m w ih =>
      let r := m*q+1
      have hq : q.Prime := (hC.2 0 (Nat.zero_le _)).2
      have hr : r.Prime := by
        simpa only [List.take_succ_cons,List.take_zero,readPrimePath] using (hC.2 1 (by simp)).2
      have hTail : cutoffPrimeWord 2 r w :=
        ⟨fun a ha=>hC.1 a (List.mem_cons_of_mem _ ha),fun i hi=>hC.2 (i+1) (by simp; omega)⟩
      have hqr : q∈(r-1).primeFactors := by
        refine Nat.mem_primeFactors.mpr ⟨hq,?_,by have := hr.two_le;omega⟩
        unfold r
        rw [Nat.add_sub_cancel,Nat.mul_comm]
        exact dvd_mul_right q m
      exact PrimeChain.descend hqr (ih r hTail)

/-- The supplied source input may be expressed directly using its
genuine length-j prime chains (rather than Lean word encodings). -/
def PrattEulerLateGenuineStripeSeed (n X : ℕ) (T ε : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → (q:ℝ)≤Real.exp ((1-ε/4)*T) →
    let S := prattLiteralProgressionPrimeSet X q
    let J := ⌊Real.exp ((1-ε/4)*T)/(q:ℝ)⌋₊
    ∀ r<J, ∃ i : Fin S.card, i.val%J=r ∧ ∃ p∈n.primeFactors,
      PrimeChain (S.orderEmbOfFin rfl i) p (⌊T⌋₊-1)

theorem pratt_euler_late_genuine_stripe_iff (n X : ℕ) (T ε : ℝ) (hn : 0<n) :
    PrattEulerLateGenuineStripeSeed n X T ε ↔ PrattEulerLateStripeSeed n X T ε := by
  constructor
  · intro h q hq hCut
    dsimp only
    intro r hr
    obtain ⟨i,hi,p,hp,hpC⟩ := h q hq hCut r hr
    obtain ⟨w,hL,hW,hP⟩ := (pratt_late_chain_word_equiv _ _ _ (Nat.prime_of_mem_primeFactors hp)).mp hpC
    exact ⟨i,hi,w,hL,hW,hP.symm ▸ Nat.dvd_of_mem_primeFactors hp⟩
  · intro h q hq hCut
    dsimp only
    intro r hr
    obtain ⟨i,hi,w,hL,hW,hD⟩ := h q hq hCut r hr
    let p₁ := (prattLiteralProgressionPrimeSet X q).orderEmbOfFin rfl i
    have hp : (readPrimePath p₁ w).Prime := by simpa using (hW.2 w.length le_rfl).2
    exact ⟨i,hi,_,Nat.mem_primeFactors.mpr ⟨hp,hD,hn.ne'⟩,
      (pratt_late_chain_word_equiv _ _ _ hp).mpr ⟨w,hL,hW,rfl⟩⟩

#print axioms pratt_euler_late_genuine_stripe_iff
end
end Pratt
