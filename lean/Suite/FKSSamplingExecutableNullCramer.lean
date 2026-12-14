import Suite.FKSSamplingExecutableNullPrefix
import Suite.FKSSamplingRectangleCramer

namespace FKS
open scoped BigOperators Matrix
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- Cramer bound for any actual ordered Gaussian output on a bounded
integer row system encoded as an equivalent executable row list. -/
theorem sampling_exec_bounded_null_cramer (cols : List E) (hCols : cols.Nodup)
    (rows : List (E→ℚ)) (A : I→E→ℤ) (hA : ∀ i e,|A i e|≤1)
    (hK : ∀ z : E→ℚ,samplingRowKernel rows z ↔ ∀ i,∑ e,(A i e:ℚ)*z e=0)
    (d : E→ℚ) (hd : samplingExecNull cols rows=some d) :
    let B := ((Fintype.card E).factorial:ℤ)*((max 1 (Fintype.card I):ℕ):ℤ)^(Fintype.card E)
    ∃ (D : ℤ) (X : E→ℤ),0<D ∧ D≤B ∧
      (∀ i,|X i|≤B) ∧ ∀ i,d i=(X i:ℚ)/(D:ℚ) := by
  classical
  intro B
  obtain ⟨P,f,S,hDecomp,hF,hSupport,hInd⟩ :=
    sampling_exec_null_first_free cols rows hCols d hd
  let T := P.toFinset
  have hfP : f∉P := by
    have H := hCols
    rw [hDecomp,List.nodup_append] at H
    exact fun h=>H.2.2 h List.mem_cons_self
  have hfT : f∉T := fun h=>hfP (List.mem_toFinset.mp h)
  let Q : Matrix I ↥T ℤ := fun i e=>A i e.val
  let b (i : I) := -A i f
  have hAK : ∀ y : ↥T→ℚ,(Q.map (Int.castRingHom ℚ))*ᵥy=0→y=0 := by
    intro y hy
    let z (i : E) : ℚ := if hi:i∈T then y ⟨i,hi⟩ else 0
    have hSZ : samplingVectorIn P z := by
      intro i hi
      have H : i∉T := fun H=>hi (List.mem_toFinset.mp H)
      simp [z,H]
    have hRZ (e : I) : ∑ i,(A e i:ℚ)*z i=0 := by
      have H := congrFun hy e
      change (∑ i : ↥T,(A e i.val:ℚ)*y i)=0 at H
      have HH : (∑ i∈T,(A e i:ℚ)*z i)=
          ∑ i : ↥T,(A e i.val:ℚ)*y i := by
        rw [Finset.sum_subtype T (fun _=>Iff.rfl)]
        apply Finset.sum_congr rfl
        intro i _
        simp [z,i.property]
      rw [← HH] at H
      rwa [← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi=>by simp [z,hi])]
    have hZK : samplingRowKernel rows z := (hK z).mpr hRZ
    have hZero := hInd z hSZ hZK
    funext i
    have H := congrFun hZero i.val
    simpa [z,i.property] using H
  have hFull := (hK d).mp ((sampling_exec_null_correct cols rows hCols).1 d hd).2.2
  have hSol : (Q.map (Int.castRingHom ℚ))*ᵥ(fun i : ↥T=>d i.val)=(fun i=>(b i:ℚ)) := by
    funext e
    change (∑ i : ↥T,(A e i.val:ℚ)*d i.val)=(-A e f:ℤ)
    let F (i : E) : ℚ := (A e i:ℚ)*d i
    have HH : (∑ i∈insert f T,F i)=∑ i,F i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have H : i∉P++[f] := by simpa [T,Finset.mem_insert,List.mem_append,List.mem_singleton,or_comm] using hi
      simp [F,hSupport i H]
    rw [Finset.sum_insert hfT,Finset.sum_subtype T (fun _=>Iff.rfl)] at HH
    have H : F f+(∑ i : ↥T,F i.val)=0 := HH.trans (hFull e)
    unfold F at H
    rw [hF,mul_one] at H
    push_cast
    linarith only [H]
  obtain ⟨D,X,hD,hDB,hX,hEq⟩ := sampling_rectangle_cramer_bound Q b
    (fun i : ↥T=>d i.val) (fun i j=>hA i j.val)
    (fun i=>by simpa [b] using hA i f) hAK hSol
  have hCard : Fintype.card ↥T≤Fintype.card E :=
    Fintype.card_le_of_injective (fun i : ↥T=>i.val) Subtype.val_injective
  have hBound : ((Fintype.card ↥T).factorial:ℤ)*(Fintype.card I:ℤ)^(Fintype.card ↥T)≤B := by
    have HI : (Fintype.card I:ℤ)≤((max 1 (Fintype.card I):ℕ):ℤ) := by
      exact_mod_cast (le_max_right 1 (Fintype.card I))
    have HP : (1:ℤ)≤((max 1 (Fintype.card I):ℕ):ℤ) := by
      exact_mod_cast (le_max_left 1 (Fintype.card I))
    unfold B
    apply mul_le_mul
    · exact_mod_cast Nat.factorial_le hCard
    · exact (pow_le_pow_left₀ (by positivity) HI _).trans (pow_le_pow_right₀ HP hCard)
    · positivity
    · positivity
  let X' (i : E) : ℤ := if hi:i∈T then X ⟨i,hi⟩ else if i=f then D else 0
  refine ⟨D,X',hD,hDB.trans hBound,?_,?_⟩
  · intro i
    unfold X'
    split
    · exact (hX _).trans hBound
    · split
      · rw [abs_of_pos hD]
        exact hDB.trans hBound
      · simp only [abs_zero]
        exact hD.le.trans (hDB.trans hBound)
  · intro i
    by_cases hi : i∈T
    · simpa [X',hi] using hEq ⟨i,hi⟩
    by_cases hi' : i=f
    · subst i
      have HD : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
      simp [X',hfT,hF,div_self HD]
    · have HI : i∉P++[f] := by
        simp [show i∉P from fun h=>hi (List.mem_toFinset.mpr h),hi']
      simp [X',hi,hi',hSupport i HI]

#print axioms sampling_exec_bounded_null_cramer
end FKS
