import Suite.PrattV40QuantitativeLiteralLight

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceMultiPrefixWord (base scale eta : ℝ) (w : List ℕ) : Prop :=
  let T := (w.map (fun a : ℕ => Real.log (a:ℝ))).sum
  3*scale ≤ T ∧ T ≤ scale^2 ∧
    (w.map (highPrimeCost (Real.sqrt (Real.log base)))).sum ≤ eta*scale

def sourceMultiContinuationWord (n eta : ℝ) (s : ℕ) (w : List ℕ) : Prop :=
  let f := fun a : ℕ => Real.log (a:ℝ)
  (w.map f).sum ≤ (Real.log n)^2 ∧
    (w.map (highPrimeCost (Real.sqrt (Real.log n)))).sum ≤ eta*Real.log n ∧
    8*Real.log n ≤ ((w.take s).map f).sum

def sourceMultiPrefixLength (n μ : ℝ) (i : ℕ) : ℕ := ⌈4*((1000:ℝ)^i*n)/μ⌉₊

def sourceMultiWordAdmissible (n μ eta : ℝ) (w : List ℕ) : Prop :=
  let k := ⌈μ⌉₊
  let K := sourceMultiPrefixLength n μ (k-1)
  let s := ⌈10*Real.log n/μ⌉₊
  let J := ⌊Real.log n/μ⌋₊
  w.length = K+s+J ∧
    k ≤ 2*((Finset.range k).filter (fun i =>
      sourceMultiPrefixWord n ((1000:ℝ)^i*n) eta
        ((w.take K).drop (K-sourceMultiPrefixLength n μ i)))).card ∧
    sourceMultiContinuationWord n eta s (w.drop K)

end
end QuantitativePratt

