import Suite.FKSSamplingExecutableNullPrefix
import Suite.FKSSamplingExecutableCircuitInt
import Suite.FKSSamplingRectangleCramer

namespace FKS
open scoped BigOperators Matrix
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
variable {E : Type} [DecidableEq E] [Fintype E]

def samplingCircuitCoeffBound (m k : ℕ) : ℕ :=
  k.factorial*(m+1)^k

theorem sampling_circuit_coeff_bound_pos (m k : ℕ) : 0<samplingCircuitCoeffBound m k := by
  unfold samplingCircuitCoeffBound
  exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by omega) _)

/-- Cramer bound for the very direction returned by the executable
ordered circuit solver, using its certified independent prefix. -/
theorem sampling_exec_circuit_cramer {k : ℕ} (cols : List E) (hCols : ∀ e,e∈cols)
    (M : Fin k→Finset E) (hk : Fintype.card E+1<k) (d : Fin k→ℚ)
    (hd : samplingExecCircuit cols M=some d) :
    let B := (samplingCircuitCoeffBound (Fintype.card E) k:ℤ)
    ∃ (D : ℤ) (X : Fin k→ℤ),0<D ∧ D≤B ∧
      (∀ i,|X i|≤B) ∧ ∀ i,d i=(X i:ℚ)/(D:ℚ) := by
  classical
  intro B
  let R : List (Fin k→ℚ) := (fun _=>(1:ℚ))::cols.map (fun e j=>if e∈M j then 1 else 0)
  obtain ⟨v,hv,_,_,hSum,hM⟩ := sampling_exec_circuit_correct cols hCols M hk
  have hvd : v=d := Option.some.inj (hv.symm.trans hd)
  subst v
  obtain ⟨P,f,S,hDecomp,hF,hSupport,hInd⟩ :=
    sampling_exec_null_first_free (List.finRange k) R (List.nodup_finRange k) d hd
  let T := P.toFinset
  have hfP : f∉P := by
    have H := List.nodup_finRange k
    rw [hDecomp,List.nodup_append] at H
    exact fun h=>H.2.2 h List.mem_cons_self
  have hfT : f∉T := fun h=>hfP (List.mem_toFinset.mp h)
  let A : Matrix (Option E) ↥T ℤ := fun e i=>samplingCircuitRow M e i.val
  let b (e : Option E) := -samplingCircuitRow M e f
  have hSmall (e : Option E) (i : Fin k) : |samplingCircuitRow M e i|≤1 := by
    cases e with
    | none => norm_num [samplingCircuitRow]
    | some e => by_cases H : e∈M i <;> simp [samplingCircuitRow,H]
  have hAK : ∀ y : ↥T→ℚ,(A.map (Int.castRingHom ℚ))*ᵥy=0→y=0 := by
    intro y hy
    let z (i : Fin k) : ℚ := if hi:i∈T then y ⟨i,hi⟩ else 0
    have hSZ : samplingVectorIn P z := by
      intro i hi
      have H : i∉T := fun H=>hi (List.mem_toFinset.mp H)
      simp [z,H]
    have hRZ (e : Option E) : ∑ i,(samplingCircuitRow M e i:ℚ)*z i=0 := by
      have H := congrFun hy e
      change (∑ i : ↥T,(samplingCircuitRow M e i.val:ℚ)*y i)=0 at H
      have HH : (∑ i∈T,(samplingCircuitRow M e i:ℚ)*z i)=
          ∑ i : ↥T,(samplingCircuitRow M e i.val:ℚ)*y i := by
        rw [Finset.sum_subtype T (fun _=>Iff.rfl)]
        apply Finset.sum_congr rfl
        intro i _
        simp [z,i.property]
      rw [← HH] at H
      rwa [← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi=>by simp [z,hi])]
    have hZK : samplingRowKernel R z := by
      intro r hr
      rcases List.mem_cons.mp hr with HE|HE
      · subst r
        simpa only [samplingQDot,samplingCircuitRow,Option.elim_none,Int.cast_one] using hRZ none
      · obtain ⟨e,_,rfl⟩ := List.mem_map.mp HE
        simpa only [samplingQDot,samplingCircuitRow,Option.elim_some,apply_ite,Int.cast_one,Int.cast_zero]
          using hRZ (some e)
    have hZero := hInd z hSZ hZK
    funext i
    have H := congrFun hZero i.val
    simpa [z,i.property] using H
  have hFull (e : Option E) : ∑ i,(samplingCircuitRow M e i:ℚ)*d i=0 := by
    cases e with
    | none => simpa [samplingCircuitRow] using hSum
    | some e => simpa [samplingCircuitRow,apply_ite,ite_mul] using hM e
  have hSol : (A.map (Int.castRingHom ℚ))*ᵥ(fun i : ↥T=>d i.val)=(fun i=>(b i:ℚ)) := by
    funext e
    change (∑ i : ↥T,(samplingCircuitRow M e i.val:ℚ)*d i.val)=(-samplingCircuitRow M e f:ℤ)
    let F (i : Fin k) : ℚ := (samplingCircuitRow M e i:ℚ)*d i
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
  obtain ⟨D,X,hD,hDB,hX,hEq⟩ := sampling_rectangle_cramer_bound A b
    (fun i : ↥T=>d i.val) (fun i j=>hSmall i j.val)
    (fun i=>by simpa [b] using hSmall i f) hAK hSol
  have hCard : Fintype.card ↥T≤k := by
    have H := Fintype.card_le_of_injective (fun i : ↥T=>i.val) Subtype.val_injective
    simpa using H
  have hBound : ((Fintype.card ↥T).factorial:ℤ)*(Fintype.card (Option E):ℤ)^(Fintype.card ↥T)≤B := by
    have HC : Fintype.card (Option E)=Fintype.card E+1 := Fintype.card_option
    unfold B samplingCircuitCoeffBound
    push_cast
    rw [HC]
    apply mul_le_mul
    · exact_mod_cast Nat.factorial_le hCard
    · exact pow_le_pow_right₀ (by omega) hCard
    · positivity
    · positivity
  let X' (i : Fin k) : ℤ := if hi:i∈T then X ⟨i,hi⟩ else if i=f then D else 0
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

#print axioms sampling_exec_circuit_cramer
end FKS
