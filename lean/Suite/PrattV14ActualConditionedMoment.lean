import Suite.PrattV14ActualSelectedSaving
import Suite.PrattV14FrozenFiberAveraging

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact finite-interval Fourier norm at the ith actual r_i frequency. -/
def actualMomentFourier (D : ℕ) (hD : Squarefree D) (r : ι→ℕ) (hr : ∀ i,r i∣D)
    (S : Finset ℕ) (i : ι) (a : ZMod (r i)) : ℝ :=
  letI : NeZero (r i) := ⟨denom_ne_zero hD (hr i)⟩
  ‖∑ m∈S,ZMod.stdAddChar (a*(m:ZMod (r i)))‖

theorem actualSelectedFiberEquiv_apply_val (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι)
    (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    (hd : ∀ p,outsidePrimeOccurrence r T p.val→(d p).val∉T)
    (base : ActualFreeFrequency D r d) (x : ActualFrozenFrequency D r T d base)
    (i : {i : ι // i∈T}) :
    (actualSelectedFiberEquiv D hD r hr T d hd base x i).val =
      ((actualFrequencyFreeEquiv D hD r hr d).symm x.val).val i.val := rfl

/-- The complete literal conditioned absolute moment receives one
    coset saving for each selected slot, while all other slots are
    bounded trivially. -/
theorem actual_conditioned_moment_bound (D : ℕ) (hD : Squarefree D) (r : ι→ℕ)
    (hr : ∀ i,r i∣D) (T : Finset ι)
    (d : (p : ↥D.primeFactors)→primeOccurrences r p)
    (hd : ∀ p,outsidePrimeOccurrence r T p.val→(d p).val∉T)
    (base : ActualFreeFrequency D r d)
    [Fintype (ActualFrozenFrequency D r T d base)]
    (S : Finset ℕ) (M : ℕ) (hS : ∀ m∈S,m≤2*M) (hcard : S.card≤2*M)
    (B : ℝ) (hB1 : 1≤B) (hBM : B≤M)
    (hBd : ∀ i∈T,B≤sharedFrequencyModulus r T i) :
    (∑ x : ActualFrozenFrequency D r T d base,
      ∏ i,actualMomentFourier D hD r hr S i (((actualFrequencyFreeEquiv D hD r hr d).symm x.val).val i)) ≤
      (Fintype.card (ActualFrozenFrequency D r T d base):ℝ) *
        (Real.sqrt 6*(M:ℝ)/Real.sqrt B)^T.card * (2*(M:ℝ))^(Fintype.card ι-T.card) := by
  classical
  let E := actualFrequencyFreeEquiv D hD r hr d
  let a := (E.symm base).val
  let e := actualSelectedFiberEquiv D hD r hr T d hd base
  let X := ActualFrozenFrequency D r T d base
  let A := Real.sqrt 6*(M:ℝ)/Real.sqrt B
  let C := 2*(M:ℝ)
  letI (i : ι) : NeZero (r i) := ⟨denom_ne_zero hD (hr i)⟩
  letI (i : {i : ι // i∈T}) : Fintype (ActualSelectedResidue D r T a i.val) :=
    actualSelectedResidueFintype D hD r hr T a i.val
  let F (i : {i : ι // i∈T}) (v : ActualSelectedResidue D r T a i.val) :=
    actualMomentFourier D hD r hr S i.val v.val
  have hC : 0≤C := by dsimp [C]; positivity
  have hA : 0≤A := by dsimp [A]; positivity
  have hAbs (i : ι) (v : ZMod (r i)) : 0≤actualMomentFourier D hD r hr S i v := by
    unfold actualMomentFourier
    exact norm_nonneg _
  have hTriv (i : ι) (v : ZMod (r i)) : actualMomentFourier D hD r hr S i v≤C := by
    letI : NeZero (r i) := ⟨denom_ne_zero hD (hr i)⟩
    exact (unweighted_fourier_trivial (r i) S v).trans (by dsimp [C]; exact_mod_cast hcard)
  have hBound (i : {i : ι // i∈T}) :
      (∑ v,F i v)/(Fintype.card (ActualSelectedResidue D r T a i.val):ℝ) ≤ A :=
    actualSelected_mean_saving D hD r hr T a i.val S M hS hcard B hB1 hBM (hBd i.val i.prop)
  have hUniform := actualSelectedFiber_average D hD r hr T d hd base F
  change (∑ x : X,∏ i,F i (e x i)) / (Fintype.card X:ℝ) =
    ∏ i,(∑ v,F i v)/(Fintype.card (ActualSelectedResidue D r T a i.val):ℝ) at hUniform
  have hProd :
      (∏ i,(∑ v,F i v)/(Fintype.card (ActualSelectedResidue D r T a i.val):ℝ)) ≤ A^T.card := by
    calc
      _ ≤ ∏ _i : {i : ι // i∈T},A :=
        Finset.prod_le_prod (fun i _=>div_nonneg (Finset.sum_nonneg (fun _ _=>hAbs _ _)) (by positivity))
          (fun i _=>hBound i)
      _ = _ := by simp
  have hPOS : 0 < Fintype.card X := Fintype.card_pos_iff.mpr
    ⟨⟨base,fun _ _ _=>rfl⟩⟩
  have hpos : 0 < (Fintype.card X:ℝ) := by exact_mod_cast hPOS
  have hSum : (∑ x : X,∏ i,F i (e x i)) ≤ (Fintype.card X:ℝ)*A^T.card := by
    have H := (div_le_iff₀ hpos).mp (hUniform.le.trans hProd)
    simpa [mul_comm] using H
  have hAll (x : X) :
      (∏ i,actualMomentFourier D hD r hr S i ((E.symm x.val).val i)) ≤
        (∏ i,F i (e x i))*C^(Fintype.card ι-T.card) := by
    let G (i : ι) := actualMomentFourier D hD r hr S i ((E.symm x.val).val i)
    change (∏ i,G i)≤_
    have Hsplit : (∏ i,G i) = (∏ i∈T,G i)*(∏ i∈Finset.univ.filter (fun i=>i∉T),G i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset ι) (fun i=>i∈T) G]
      simp
    rw [Hsplit]
    have Hsel : (∏ i,F i (e x i)) = ∏ i∈T,G i := by
      simp_rw [F,e,actualSelectedFiberEquiv_apply_val]
      exact Finset.prod_coe_sort T G
    rw [Hsel]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _=>hAbs i _))
    calc
      _ ≤ ∏ _i∈Finset.univ.filter (fun i=>i∉T),C :=
        Finset.prod_le_prod (fun i _=>hAbs i _) (fun i _=>hTriv i _)
      _ = _ := by
        have HE : (Finset.univ : Finset ι).filter (fun i=>i∉T) = Finset.univ \ T := by
          ext i
          simp
        rw [HE,Finset.prod_const,Finset.card_sdiff (Finset.subset_univ T),Finset.card_univ]
  change (∑ x : X,∏ i,actualMomentFourier D hD r hr S i ((E.symm x.val).val i)) ≤
    (Fintype.card X:ℝ)*A^T.card*C^(Fintype.card ι-T.card)
  calc
    _ ≤ ∑ x : X,(∏ i,F i (e x i))*C^(Fintype.card ι-T.card) :=
      Finset.sum_le_sum (fun x _=>hAll x)
    _ = _ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hSum (pow_nonneg hC _)

#print axioms actual_conditioned_moment_bound
end
end Pratt
