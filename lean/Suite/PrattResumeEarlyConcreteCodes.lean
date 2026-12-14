import Suite.PrattResumeEarlyCodes
import Suite.PrattResumeEarlyExceptionalSuffixRow
import Suite.PrattResumeEarlyRetainedRootBudget
import Suite.PrattResumeEarlyRetainedLongSuffix

namespace Pratt
open Set Classical
open scoped BigOperators
noncomputable section

abbrev PrattEarlyCode :=
  (Σ _ : ℕ,List ℕ) ⊕
  (Σ _ : ℕ,ℕ) ⊕
  (Σ _ : ℕ,Σ _ : ℕ,Σ _ : ℕ,List ℕ) ⊕
  (Σ _ : ℕ,Σ _ : ℕ,Σ _ : List ℕ,Σ _ : ℕ,List ℕ) ⊕
  (Σ _ : ℕ,Σ _ : List ℕ,ℕ) ⊕
  (Σ _ : ℕ,Σ _ : List ℕ,Σ _ : ℕ,Σ _ : ℕ,Σ _ : ℕ,List ℕ)

def prattEarlyCodeDecode : PrattEarlyCode → (Σ _ : ℕ,List ℕ)
  | .inl c => c
  | .inr (.inl ⟨_,q⟩) => ⟨q,[]⟩
  | .inr (.inr (.inl ⟨i,_,x,u⟩)) =>
    let q := (2:ℕ)^i+1+x
    ⟨readPrimePath q u,prattEarlyBacktrace q u⟩
  | .inr (.inr (.inr (.inl ⟨_,s,v,_,u⟩))) =>
    ⟨readPrimePath s u,prattEarlyBacktrace s u++v⟩
  | .inr (.inr (.inr (.inr (.inl ⟨q,v,m⟩)))) =>
    ⟨m*q+1,q::v⟩
  | .inr (.inr (.inr (.inr (.inr ⟨q,v,i,_,x,u⟩)))) =>
    let m := (2:ℕ)^i+1+x
    ⟨readPrimePath (m*q+1) u,prattEarlyBacktrace (m*q+1) u++q::v⟩

def prattEarlyCodePay (z σ : ℝ) : PrattEarlyCode → ℝ
  | .inl ⟨p,v⟩ => prattEarlyWeight σ p*z^v.length
  | .inr (.inl ⟨_,q⟩) => prattEarlyWeight σ q
  | .inr (.inr (.inl ⟨i,_,x,u⟩)) => prattEarlyWeight σ (readPrimePath ((2:ℕ)^i+1+x) u)
  | .inr (.inr (.inr (.inl ⟨_,s,v,_,u⟩))) => prattEarlyWeight σ (readPrimePath s u)*z^v.length
  | .inr (.inr (.inr (.inr (.inl ⟨q,v,m⟩)))) => prattEarlyWeight σ (m*q+1)*z^v.length*z
  | .inr (.inr (.inr (.inr (.inr ⟨q,v,i,_,x,u⟩)))) =>
    prattEarlyWeight σ q*z^v.length*z*((q:ℝ)/(readPrimePath (((2:ℕ)^i+1+x)*q+1) u:ℝ))

def prattEarlyCodes (Good : ℕ→Prop) (K : ℝ) (I N : ℕ) : Finset PrattEarlyCode :=
  let S := (Finset.range N).filter Nat.Prime
  let J := Finset.range N
  let Bad := fun i=>((Finset.Ioc ((2:ℕ)^i) (2*(2:ℕ)^i)).filter (fun s=>s.Prime ∧ ¬Good s))
  let Heads := fun i=>prattSparsePrimeDyad ((2:ℕ)^i)
  let Lens := fun i=>Finset.Icc 1 ⌊(prattEarlyDyadLog i)^(1/32:ℝ)⌋₊
  let Suffix := fun i q j x=>prattEarlyRetainedFamily Good ((2:ℕ)^i) q 1 j (prattEarlyDyadLog i) x
  let Start := fun q : ℕ=>prattEarlyChainWords q q
  let Mark := J.sigma (fun i=>(Bad i).sigma (fun s=>(Start s).sigma
    (fun _=>(Finset.Icc 1 ⌊(Real.log (s:ℝ))^(1/32:ℝ)⌋₊).sigma
      (fun a=>prattEarlySparseSuffixWords (Real.log (s:ℝ)) a s))))
  let NoLong := J.sigma (fun i=>(Lens i).sigma (fun j=>
    (prattEarlyAffinePrimeRoots ((2:ℕ)^i) 1 0).sigma (fun x=>
      prattEarlyRetainedFamily Good ((2:ℕ)^i) 1 0 j (prattEarlyDyadLog i) x)))
  let LastOnly := S.sigma (fun q=>(Start q).sigma (fun _=>
    J.filter (fun m=>(m*q+1).Prime ∧ (Real.log (q:ℝ))^(3/4:ℝ)≤Real.log (m:ℝ))))
  let LastTail := S.sigma (fun q=>(Start q).sigma (fun _=>
    (J.filter (fun i=>I ≤ i ∧ Real.log (q:ℝ)≤3*(prattEarlyDyadLog i)^(4/3:ℝ)-2*prattEarlyDyadLog i)).sigma
      (fun i=>(Lens i).sigma (fun j=>
        (prattEarlyAffinePrimeRoots ((2:ℕ)^i) q 1).sigma (fun x=>Suffix i q j x)))))
  ((prattEarlyTruncatedWords N).filter
    (fun t=>Real.log (t.1:ℝ)≤K*(1+(t.2.length:ℝ))^44)).disjSum
      ((J.sigma Heads).disjSum (NoLong.disjSum (Mark.disjSum (LastOnly.disjSum LastTail))))

theorem pratt_early_code_pay_nonneg (z σ : ℝ) (hz : 0≤z) (c : PrattEarlyCode) :
    0≤prattEarlyCodePay z σ c := by
  have W (n : ℕ) : 0≤prattEarlyWeight σ n :=
    div_nonneg (by norm_num) (mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))
  rcases c with A|A
  · exact mul_nonneg (W _) (pow_nonneg hz _)
  rcases A with A|A
  · exact W _
  rcases A with A|A
  · exact W _
  rcases A with A|A
  · exact mul_nonneg (W _) (pow_nonneg hz _)
  rcases A with A|A
  · exact mul_nonneg (mul_nonneg (W _) (pow_nonneg hz _)) hz
  · exact mul_nonneg (mul_nonneg (mul_nonneg (W _) (pow_nonneg hz _)) hz) (by positivity)

#print axioms pratt_early_code_pay_nonneg
end
end Pratt
