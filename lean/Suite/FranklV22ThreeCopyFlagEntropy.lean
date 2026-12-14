import Suite.FranklV22ThreeCopyEntropyGrouping

namespace FranklV22ThreeCopyFlagEntropy
open Real Finset FranklV22ThreeCopyEntropyGrouping FranklV10Coupling
variable {A T : Type*} [Fintype A] [Fintype T]

theorem entropy_term_product {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    entropyTerm (a*b)=a*entropyTerm b+b*entropyTerm a := by
  unfold entropyTerm
  rcases eq_or_lt_of_le ha with he|he
  · simp [←he]
  rcases eq_or_lt_of_le hb with he'|he'
  · simp [←he']
  rw [log_mul he.ne' he'.ne']
  ring

/-- Revealing the flag costs at most its own entropy and makes the
weighted average conditional entropy exact. -/
theorem mixture_entropy_upper (w : T→ℝ) (r : T→A→ℝ)
    (hw : ∀ t,0≤w t) (hr : ∀ t a,0≤r t a) (hrT : ∀ t,∑ a,r t a=1) :
    (∑ a,entropyTerm (∑ t,w t*r t a))≤
      (∑ t,entropyTerm (w t))+(∑ t,w t*(∑ a,entropyTerm (r t a))) := by
  have h := joint_entropy_at_least_first (fun z : A×T => w z.2*r z.2 z.1)
    (fun z => mul_nonneg (hw z.2) (hr z.2 z.1))
  apply h.trans_eq
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [entropy_term_product (hw _) (hr _ _),sum_add_distrib,←mul_sum,←sum_mul,hrT,one_mul]
  ring

end FranklV22ThreeCopyFlagEntropy
#print axioms FranklV22ThreeCopyFlagEntropy.mixture_entropy_upper
