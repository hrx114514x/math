import Suite.FKSSamplingGaussianForwardTrace

namespace FKS
open scoped BigOperators Matrix
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4900000
variable {I E P : Type} [DecidableEq P] [Fintype P]

/-- A bound on numerator and denominator of the rational value as stored
in Lean: not a real norm bound. -/
def samplingRationalBitsBox (B : ℤ) (q : ℚ) : Prop :=
  |q.num|≤B ∧ (q.den:ℤ)≤B

theorem sampling_rat_box_of_ratio (N D B : ℤ) (hD : D≠0)
    (hN : |N|≤B) (hB : |D|≤B) :
    samplingRationalBitsBox B ((N:ℚ)/(D:ℚ)) := by
  obtain ⟨c,hN',hD'⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den N hD
  let q := (N:ℚ)/(D:ℚ)
  change N=c*q.num at hN'
  change D=c*(q.den:ℤ) at hD'
  change |q.num|≤B ∧ (q.den:ℤ)≤B
  have hc : c≠0 := by
    intro H
    apply hD
    rw [hD',H,zero_mul]
  have hC : (1:ℤ)≤|c| := by have H := abs_pos.mpr hc; omega
  have hdPos : (0:ℤ)<q.den := by exact_mod_cast q.den_pos
  refine ⟨?_,?_⟩
  · calc
      |q.num| = 1*|q.num| := (one_mul _).symm
      _ ≤ |c| * |q.num| := mul_le_mul_of_nonneg_right hC (abs_nonneg _)
      _ = |N| := by conv_rhs => rw [hN',abs_mul]
      _ ≤ B := hN
  · calc
      (q.den:ℤ) = 1*(q.den:ℤ) := (one_mul _).symm
      _ ≤ |c| * (q.den:ℤ) := mul_le_mul_of_nonneg_right hC hdPos.le
      _ = |D| := by conv_rhs => rw [hD',abs_mul,abs_of_pos hdPos]
      _ ≤ B := hB

theorem sampling_rat_box_mono (q : ℚ) {B C : ℤ} (h : samplingRationalBitsBox B q)
    (H : B≤C) : samplingRationalBitsBox C q := ⟨h.1.trans H,h.2.trans H⟩

theorem sampling_rat_box_mul (u v : ℚ) (B C : ℤ)
    (hu : samplingRationalBitsBox B u) (hv : samplingRationalBitsBox C v) :
    samplingRationalBitsBox (B*C) (u*v) := by
  have hU : (u.den:ℚ)≠0 := by exact_mod_cast u.den_pos.ne'
  have hV : (v.den:ℚ)≠0 := by exact_mod_cast v.den_pos.ne'
  have H : u*v=((u.num*v.num:ℤ):ℚ)/(((u.den:ℤ)*(v.den:ℤ):ℤ):ℚ) := by
    push_cast
    rw [← div_mul_div_comm,Rat.num_div_den,Rat.num_div_den]
  rw [H]
  apply sampling_rat_box_of_ratio
  · positivity
  · rw [abs_mul]
    exact mul_le_mul hu.1 hv.1 (abs_nonneg _) (le_trans (abs_nonneg _) hu.1)
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul hu.2 hv.2 (by positivity) (le_trans (abs_nonneg _) hu.1)

theorem sampling_rat_box_sub (u v : ℚ) (B C : ℤ)
    (hu : samplingRationalBitsBox B u) (hv : samplingRationalBitsBox C v) :
    samplingRationalBitsBox (2*(B*C)) (u-v) := by
  have hU : (u.den:ℚ)≠0 := by exact_mod_cast u.den_pos.ne'
  have hV : (v.den:ℚ)≠0 := by exact_mod_cast v.den_pos.ne'
  have HB : 0≤B := (abs_nonneg _).trans hu.1
  have HC : 0≤C := (abs_nonneg _).trans hv.1
  have H : u-v=((u.num*(v.den:ℤ)-v.num*(u.den:ℤ):ℤ):ℚ)/
      (((u.den:ℤ)*(v.den:ℤ):ℤ):ℚ) := by
    push_cast
    conv_lhs => rw [← (Rat.num_div_den u),← (Rat.num_div_den v)]
    field_simp [hU,hV] <;> ring
  rw [H]
  apply sampling_rat_box_of_ratio
  · positivity
  · calc
      _ ≤ |u.num*(v.den:ℤ)|+|v.num*(u.den:ℤ)| := abs_sub _ _
      _ ≤ B*C+C*B := by
        simp only [abs_mul,abs_of_nonneg (show (0:ℤ)≤u.den by positivity),
          abs_of_nonneg (show (0:ℤ)≤v.den by positivity)]
        exact add_le_add (mul_le_mul hu.1 hv.2 (by positivity) HB)
          (mul_le_mul hv.1 hu.2 (by positivity) HC)
      _ = _ := by ring
  · rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul hu.2 hv.2 (by positivity) HB).trans (by nlinarith only [mul_nonneg HB HC])

namespace SamplingGaussianTableau

variable {A : I→E→ℤ} {T : I→E→ℚ}

theorem minor_size (H : SamplingGaussianTableau A T P) (hA : ∀ i e,|A i e|≤1)
    (i : I) (e : E) :
    |H.pivotMinor.det|≤((Fintype.card P).factorial:ℤ) ∧
    |(samplingBorderMinor H.pivotMinor (fun j=>A (H.pivotRow j) e)
      (fun j=>A i (H.pivotCol j)) (A i e)).det|≤((Fintype.card P+1).factorial:ℤ) :=
  sampling_gaussian_border_minor_size _ _ _ _ (fun a b=>hA _ _) (fun _=>hA _ _)
    (fun _=>hA _ _) (hA i e)

theorem entry_box (H : SamplingGaussianTableau A T P) (hA : ∀ i e,|A i e|≤1)
    (i : I) (e : E) : samplingRationalBitsBox ((Fintype.card P+1).factorial:ℤ) (T i e) := by
  obtain ⟨h₁,h₂⟩ := H.minor_size hA i e
  rw [H.entry_minor]
  apply sampling_rat_box_of_ratio _ _ _ H.nonzeroMinor h₂
  exact h₁.trans (by exact_mod_cast Nat.factorial_le (show Fintype.card P≤Fintype.card P+1 by omega))

/-- The actual division used during elimination cancels the common
old minor. Its reduced numerator and denominator obey the same bound
as the forward table, not a repeated squaring bound. -/
theorem ratio_box (H : SamplingGaussianTableau A T P) (hA : ∀ i e,|A i e|≤1)
    (i p : I) (c : E) (hp : T p c≠0) :
    samplingRationalBitsBox ((Fintype.card P+1).factorial:ℤ) (T i c/T p c) := by
  let N (j : I) := (samplingBorderMinor H.pivotMinor (fun z=>A (H.pivotRow z) c)
    (fun z=>A j (H.pivotCol z)) (A j c)).det
  have hP : N p≠0 := by
    intro HZ
    apply hp
    rw [H.entry_minor p c]
    change (N p:ℚ)/(H.pivotMinor.det:ℚ)=0
    simp [HZ]
  have hCq : (H.pivotMinor.det:ℚ)≠0 := by exact_mod_cast H.nonzeroMinor
  have hPq : (N p:ℚ)≠0 := by exact_mod_cast hP
  have hEq : T i c/T p c=(N i:ℚ)/(N p:ℚ) := by
    rw [H.entry_minor i c,H.entry_minor p c]
    change ((N i:ℚ)/(H.pivotMinor.det:ℚ))/((N p:ℚ)/(H.pivotMinor.det:ℚ))=_
    field_simp [hCq,hPq]
  rw [hEq]
  exact sampling_rat_box_of_ratio _ _ _ hP (H.minor_size hA i c).2 (H.minor_size hA p c).2

end SamplingGaussianTableau

/-- All actual forward stored cells, pivot divisors, ratios, products
and subtractions have polynomial bit widths. The bound is stated at
the value level (normalized rational numerator/denominator). -/
theorem sampling_exec_forward_arithmetic_boxes (A : I→E→ℤ) (ids : List I) (cols : List E)
    (hA : ∀ i e,|A i e|≤1) (f : SamplingGaussianFrame E)
    (hf : f∈samplingExecGaussianForwardTrace cols (ids.map (fun i e=>(A i e:ℚ)))) :
    let B := ((cols.length+1).factorial:ℤ)
    (∀ a∈f.rows,∀ e,samplingRationalBitsBox B (a e)) ∧
    ∀ p,f.pivot=some p→
      p f.col≠0 ∧ (∀ a∈f.rows,∀ e,
        samplingRationalBitsBox B (a f.col/p f.col) ∧
        samplingRationalBitsBox (B*B) ((a f.col/p f.col)*p e) ∧
        samplingRationalBitsBox (2*(B*(B*B))) (samplingRowEliminate f.col p a e)) := by
  intro B
  obtain ⟨Q,iEq,iFin,U,⟨HU⟩,hDim,hRows,hPivot⟩ := sampling_forward_trace_certified A ids cols f hf
  have hB : ((Fintype.card Q+1).factorial:ℤ)≤B := by
    change ((Fintype.card Q+1).factorial:ℤ)≤((cols.length+1).factorial:ℤ)
    exact_mod_cast Nat.factorial_le (Nat.succ_le_succ hDim)
  have HCells (a : E→ℚ) (ha : a∈f.rows) (e : E) : samplingRationalBitsBox B (a e) := by
    rw [hRows] at ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact sampling_rat_box_mono _ (HU.entry_box hA i e) hB
  refine ⟨HCells,?_⟩
  intro p hp
  have hFind : f.rows.find? (fun t=>decide (t f.col≠0))=some p := hPivot.symm.trans hp
  have hP : p f.col≠0 := of_decide_eq_true
    (List.find?_some (p:=fun t : E→ℚ=>decide (t f.col≠0)) hFind)
  have hpR := List.mem_of_find?_eq_some hFind
  refine ⟨hP,?_⟩
  intro a ha e
  have hQu : samplingRationalBitsBox B (a f.col/p f.col) := by
    rw [hRows] at ha hpR
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hpR
    exact sampling_rat_box_mono _ (HU.ratio_box hA i j f.col hP) hB
  have hProd := sampling_rat_box_mul _ _ B B hQu (HCells p hpR e)
  exact ⟨hQu,hProd,sampling_rat_box_sub _ _ B (B*B) (HCells a ha e) hProd⟩

#print axioms sampling_exec_forward_arithmetic_boxes
end FKS
