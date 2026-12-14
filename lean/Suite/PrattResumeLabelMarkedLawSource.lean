import Suite.PrattResumeLabelMarkedDivisorLaw

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section

def prattLabelSourceCutoff (X : ℕ) : Finset ℕ :=
  Finset.Icc 1 ⌊(X:ℝ)*Real.exp (-Real.sqrt (Real.log (X:ℝ)))⌋₊

def prattLabelSourceShape (d : ℕ) : Prop :=
  d.Prime ∨ ∃ p q : ℕ,p.Prime ∧ q.Prime ∧ p≠q ∧ d=p*q

theorem pratt_label_source_shape_card {d : ℕ} (hd : prattLabelSourceShape d) :
    d.primeFactors.card≤2 := by
  rcases hd with hp | ⟨p,q,hp,hq,_,rfl⟩
  · rw [hp.primeFactors,Finset.card_singleton]
    omega
  · rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors]
    exact (Finset.card_union_le _ _).trans (by simp)

theorem pratt_label_source_cutoff_subset (X : ℕ) :
    prattLabelValidDivisors X ⊆ prattLabelSourceCutoff X := by
  intro d hd
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1,
    Nat.le_floor ((Finset.mem_filter.mp hd).2.2)⟩

theorem pratt_label_source_cutoff_valid (X d : ℕ) (hd : d∈prattLabelSourceCutoff X)
    (hShape : prattLabelSourceShape d) : d∈prattLabelValidDivisors X := by
  have hR : (d:ℝ)≤(X:ℝ)*Real.exp (-Real.sqrt (Real.log (X:ℝ))) :=
    (Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.mp hd).2
  have hExp : Real.exp (-Real.sqrt (Real.log (X:ℝ)))≤1 := by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
  have hN : d ≤ X := by
    exact_mod_cast hR.trans ((mul_le_mul_of_nonneg_left hExp (Nat.cast_nonneg X)).trans_eq (mul_one _))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1,by omega⟩,
    pratt_label_source_shape_card hShape,hR⟩

/-- The manuscript's marked divisors lemma with precisely its prime and
distinct-semiprime support and unrestricted sums over the positive cut-off. -/
theorem pratt_labels_marked_divisors_source (H : PrattLabelsExternalH) (a A : ℝ)
    (ha : 0<a) (ha' : a<1/2) (hA : 0<A) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ X : ℕ in atTop,let U := Real.log (X:ℝ)
    ∀ W : ℕ→ℝ, (∀ d,|W d|≤U^3) →
      (∀ d, W d≠0 → d∈prattLabelSourceCutoff X ∧ prattLabelSourceShape d) →
      |(∑ p∈(Finset.Icc (X+1) (2*X)).filter Nat.Prime,∑ d∈(p-1).divisors,W d)-
        ((X:ℝ)/U)*(∑ d∈prattLabelSourceCutoff X,W d/(d.totient:ℝ))|≤
        K*((X:ℝ)*U^(-A)+(X:ℝ)*U^(-a)*
          (∑ d∈prattLabelSourceCutoff X,|W d|/((d:ℝ)*Real.log ((X:ℝ)/d)))) := by
  obtain ⟨K,hK,HK⟩ := pratt_label_marked_divisor_law H a A ha ha' hA
  refine ⟨K,hK,?_⟩
  filter_upwards [HK] with X HX
  dsimp only
  intro W hW hS
  have hS' (d : ℕ) (hd : d∉prattLabelValidDivisors X) : W d=0 := by
    by_contra h
    exact hd (pratt_label_source_cutoff_valid X d (hS d h).1 (hS d h).2)
  have HR := HX W hW hS'
  have hs₁ : (∑ d∈prattLabelValidDivisors X,W d/(d.totient:ℝ))=
      (∑ d∈prattLabelSourceCutoff X,W d/(d.totient:ℝ)) :=
    Finset.sum_subset (pratt_label_source_cutoff_subset X)
      (fun d _ hd=>by rw [hS' d hd,zero_div])
  have hs₂ : prattLabelDivisorBudget X W =
      ∑ d∈prattLabelSourceCutoff X,|W d|/((d:ℝ)*Real.log ((X:ℝ)/d)) :=
    Finset.sum_subset (pratt_label_source_cutoff_subset X)
      (fun d _ hd=>by rw [hS' d hd,abs_zero,zero_div])
  rwa [hs₁,hs₂] at HR

#print axioms pratt_labels_marked_divisors_source
end
end Pratt
