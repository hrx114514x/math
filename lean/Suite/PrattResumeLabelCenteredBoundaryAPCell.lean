import Suite.PrattResumeLabelCenteredWeightedAPDyad

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1900000

def prattLabelAPSourcePairs (X Q M : ℕ) : Finset (ℕ×ℕ) :=
  (((Finset.Icc (X+1) (2*X)).filter Nat.Prime)×ˢ
    ((Finset.range Q).filter (fun j=>(Q+1+j).Prime))).filter
      (fun z=> let q := Q+1+z.2
        q∣z.1-1 ∧ M < (z.1-1)/q ∧ (z.1-1)/q ≤ 2*M)

def prattLabelAPActualCell (X Q M : ℕ) (w : ℕ→ℝ) : ℝ :=
  ∑ z∈prattLabelAPSourcePairs X Q M,w (Q+1+z.2)

/-- The genuine boundary π-cell of pairs (source prime, dividing
prime) is injected into the AP count, with all multiplicities retained. -/
theorem pratt_label_AP_actual_cell_le (X Q M : ℕ) (w : ℕ→ℝ) (hw : ∀ q,0≤w q) :
    prattLabelAPActualCell X Q M w≤prattWeightedAPPrimeDyad Q M w := by
  let P := (Finset.range Q).filter (fun j=>(Q+1+j).Prime)
  let R := Finset.Ioc M (2*M)
  let S := (P×ˢR).filter (fun z=>(z.2*(Q+1+z.1)+1).Prime)
  let V := prattLabelAPSourcePairs X Q M
  let F (z : ℕ×ℕ) : ℕ×ℕ := (z.2,(z.1-1)/(Q+1+z.2))
  let W (z : ℕ×ℕ) := w (Q+1+z.1)
  have hPair (z : ℕ×ℕ) (hz : z∈V) :
      (z.1.Prime ∧ z.2∈P) ∧
        (Q+1+z.2∣z.1-1 ∧ M<(z.1-1)/(Q+1+z.2) ∧ (z.1-1)/(Q+1+z.2)≤2*M) := by
    obtain ⟨hA,hB⟩:=Finset.mem_filter.mp hz
    obtain ⟨hz₁,hz₂⟩:=Finset.mem_product.mp hA
    exact ⟨⟨(Finset.mem_filter.mp hz₁).2,hz₂⟩,hB⟩
  have hRev (z : ℕ×ℕ) (hz : z∈V) : (F z).2 * (Q+1+z.2)+1=z.1 := by
    obtain ⟨⟨hp,hj⟩,hD,_,_⟩:=hPair z hz
    have hp₁ := hp.one_lt.le
    unfold F
    rw [Nat.div_mul_cancel hD,Nat.sub_add_cancel hp₁]
  have hFS : V.image F⊆S := by
    intro r hr
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hr
    obtain ⟨⟨hp,hj⟩,hD,hM,hM'⟩:=hPair z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hj,Finset.mem_Ioc.mpr ⟨hM,hM'⟩⟩,?_⟩
    exact (hRev z hz).symm ▸ hp
  have hInj : Set.InjOn F (↑V : Set (ℕ×ℕ)) := by
    intro z hz z' hz' HE
    have Hq : z.2=z'.2 := congrArg Prod.fst HE
    have Hm := congrArg Prod.snd HE
    apply Prod.ext _ Hq
    rw [←hRev z hz,←hRev z' hz',Hq,Hm]
  have hSum : (∑ z∈S,W z)=prattWeightedAPPrimeDyad Q M w := by
    unfold S
    rw [Finset.sum_filter,Finset.sum_product]
    unfold prattWeightedAPPrimeDyad
    apply Finset.sum_congr rfl
    intro j hj
    unfold W dyadicPrimeSuccessorCount
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases H : (m*(Q+1+j)+1).Prime <;> simp [H]
  change (∑ z∈V,W (F z))≤_
  rw [←Finset.sum_image hInj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hFS (fun z _ _=>hw _)).trans_eq hSum

#print axioms pratt_label_AP_actual_cell_le
end
end Pratt
