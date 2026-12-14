import Suite.FKSSamplingCapacityUnifiedWidth

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 3500000

def SamplingGaussianUniformBox {E : Type} [DecidableEq E] [Fintype E]
    (cols : List E) (R : List (E→ℚ)) (W : ℤ) : Prop :=
  let run := samplingExecNullCachedTrace cols cols R
  (∀ f∈run.forward,
    (∀ a∈f.rows,∀ e,samplingRationalBitsBox W (a e)) ∧
    ∀ p,f.pivot=some p→p f.col≠0 ∧ ∀ a∈f.rows,∀ e,
      samplingRationalBitsBox W (a f.col/p f.col) ∧
      samplingRationalBitsBox W ((a f.col/p f.col)*p e) ∧
      samplingRationalBitsBox W (samplingRowEliminate f.col p a e)) ∧
  (∀ d,run.result=some d→
    ∀ f∈run.backward,
      (∀ e,samplingRationalBitsBox W (f.pivot e) ∧ samplingRationalBitsBox W (f.tail e) ∧
        samplingRationalBitsBox W (f.pivot e*f.tail e)) ∧
      (∀ sub : Finset E,samplingRationalBitsBox W (∑ e∈sub,f.pivot e*f.tail e)) ∧
      samplingRationalBitsBox W (-samplingQDot f.pivot f.tail/f.pivot f.col) ∧
      ∀ e,samplingRationalBitsBox W
        (f.tail e+(-samplingQDot f.pivot f.tail/f.pivot f.col)*samplingQUnit f.col e))

theorem sampling_gaussian_uniform_box {E : Type} [DecidableEq E] [Fintype E]
    (cols : List E) (R : List (E→ℚ)) (rows' U : ℕ)
    (hU : samplingGaussianPolynomialWidth rows' cols.length (Fintype.card E)≤U)
    (hRun : SamplingGaussianArithmeticBounds cols R ((cols.length+1).factorial:ℤ)
      (((Fintype.card E).factorial:ℤ)*((max 1 rows':ℕ):ℤ)^(Fintype.card E))) :
    SamplingGaussianUniformBox cols R ((2:ℤ)^U) := by
  obtain ⟨hB,hC,hBC,hBB,hFw,hS,hSB,hBw⟩ :=
    sampling_gaussian_numeric_width rows' cols.length (Fintype.card E)
  have hPow : (2:ℤ)^samplingGaussianPolynomialWidth rows' cols.length (Fintype.card E)≤(2:ℤ)^U :=
    pow_le_pow_right₀ (by norm_num) hU
  constructor
  · intro f hf
    obtain ⟨H₁,H₂⟩ := hRun.1 f hf
    refine ⟨fun a ha e=>sampling_rat_box_mono _ (H₁ a ha e) (hB.trans hPow),?_⟩
    intro p hp
    refine ⟨(H₂ p hp).1,?_⟩
    intro a ha e
    obtain ⟨h₁,h₂,h₃⟩ := (H₂ p hp).2 a ha e
    exact ⟨sampling_rat_box_mono _ h₁ (hB.trans hPow),
      sampling_rat_box_mono _ h₂ (hBB.trans hPow),
      sampling_rat_box_mono _ h₃ (hFw.trans hPow)⟩
  · intro d hd f hf
    obtain ⟨H₁,H₂,H₃,H₄⟩ := hRun.2 d hd f hf
    exact ⟨fun e=>⟨sampling_rat_box_mono _ (H₁ e).1 (hB.trans hPow),
      sampling_rat_box_mono _ (H₁ e).2.1 (hC.trans hPow),
      sampling_rat_box_mono _ (H₁ e).2.2 (hBC.trans hPow)⟩,
      fun sub=>sampling_rat_box_mono _ (H₂ sub) (hS.trans hPow),
      sampling_rat_box_mono _ H₃ (hSB.trans hPow),
      fun e=>sampling_rat_box_mono _ (H₄ e) (hBw.trans hPow)⟩

theorem sampling_actual_tracked_circuit_receivers {E : Type} [DecidableEq E] [Fintype E]
    (cols : List E) (hCols : ∀ e,e∈cols) {k : ℕ}
    (hk : k≤Fintype.card E+2) (M : Fin k→Finset E) (n v d shell : ℕ) :
    SamplingGaussianUniformBox (List.finRange k)
      ((fun _ : Fin k=>(1:ℚ))::cols.map (fun e j=>if e∈M j then 1 else 0))
      ((2:ℤ)^samplingTrackedOrdinaryWidth n (Fintype.card E) v d shell) := by
  let m := Fintype.card E
  obtain ⟨_,_,hg,_⟩ := sampling_tracked_ordinary_caps n m v d shell
  have hU := (sampling_gaussian_width_monotone (r:=m+1) (R:=m+v+1)
    (c:=k) (C:=m+2) (a:=k) (A:=m+2) (by omega) hk hk).trans hg
  have H := sampling_circuit_gaussian_arithmetic_bounds cols hCols M
  apply sampling_gaussian_uniform_box _ _ (m+1) _
    (by simpa only [List.length_finRange,Fintype.card_fin] using hU)
  simpa only [List.length_finRange,Fintype.card_fin,samplingCircuitCoeffBound,
    max_eq_right (show 1≤m+1 by omega),Nat.cast_pow,Nat.cast_mul] using H

theorem sampling_actual_tracked_tight_receivers {I E : Type} [DecidableEq I] [Fintype I]
    [DecidableEq E] [Fintype E] (rows : List I) (hRows : ∀ i,i∈rows)
    (A : I→E→ℤ) (b : I→ℤ) (x : E→ℚ) (cols : List E) (hCols : ∀ e,e∈cols)
    (hNd : cols.Nodup) (hA : ∀ i e,|A i e|≤1)
    (n v d shell : ℕ) (hI : Fintype.card I≤Fintype.card E+v+1) :
    let R := samplingExecTight rows (fun i e=>(A i e:ℚ)) (fun i=>(b i:ℚ)) x
    SamplingGaussianUniformBox cols R
      ((2:ℤ)^samplingTrackedOrdinaryWidth n (Fintype.card E) v d shell) := by
  let m := Fintype.card E
  let T := {i : I // samplingExecRow (fun j e=>(A j e:ℚ)) x i=(b i:ℚ)}
  classical
  have hlen : cols.length=m := by
    have h : cols.toFinset=(Finset.univ : Finset E) :=
      Finset.eq_univ_of_forall (fun e=>List.mem_toFinset.mpr (hCols e))
    simpa [List.toFinset_card_of_nodup hNd] using congrArg Finset.card h
  have hT : Fintype.card T≤m+v+1 :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hI
  obtain ⟨_,_,hg,_⟩ := sampling_tracked_ordinary_caps n m v d shell
  have H := sampling_tight_gaussian_arithmetic_bounds rows hRows A b x cols hCols hNd hA
  exact sampling_gaussian_uniform_box _ _ (Fintype.card T) _
    ((sampling_gaussian_width_monotone hT (by omega) (by omega)).trans hg) H

#print axioms sampling_actual_tracked_tight_receivers
#print axioms sampling_actual_tracked_circuit_receivers
end FKS
