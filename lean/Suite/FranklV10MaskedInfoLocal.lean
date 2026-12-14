import Suite.FranklV10MaskedTraceProduct

namespace FranklV10MaskedInfoLocal
open Finset Real FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedCoarsen
open FranklV10MaskedProduct FranklV10MaskedActual FranklV10MaskedTraceProduct
noncomputable section
variable {U V A : Type*} [Fintype A] [DecidableEq A]

def siteRate (T : Finset V) (q : V→ℝ) (y : V→ℕ→Bool) (k : ℕ) :=
  ∑ v∈T.filter (fun v => y v k=true),q v

theorem event_true (T : Finset V) (q : V→ℝ) (hq : ∑ v∈T,q v=1) :
    eventMass T q (fun _ => True)=1 := by simp [eventMass,hq]

theorem rate_as_event (T : Finset V) (q : V→ℝ) (y : V→ℕ→Bool) (k : ℕ) :
    siteRate T q y k=eventMass T q (fun v => y v k=true) := by
  unfold siteRate eventMass
  rw [sum_filter]

theorem local_bit_zero_entropy : bitEntropy 0=0 := by simp [bitEntropy,entropyTerm,log_one]

/-- Independent input product: exact finite conditional entropy of a
selected intersection coordinate, both before and after disclosing
the selected first bit. The coordinate may depend on the past. -/
theorem selected_bit_entropies (S : Finset U) (T : Finset V) (p : U→ℝ) (q : V→ℝ)
    (x : U→ℕ→Bool) (y : V→ℕ→Bool) (f : U→A) (idx : A→ℕ) (hq : ∑ v∈T,q v=1) :
    let xb := fun u => x u (idx (f u))
    let z := fun uv : U×V => xb uv.1 && y uv.2 (idx (f uv.1))
    let m := fiberMass S p f
    let r := fiberMass (S.filter (fun u => xb u=true)) p f
    conditionalEntropy (S×ˢT) (fun uv => p uv.1*q uv.2) z (fun uv => f uv.1) =
      (∑ a : A,m a*bitEntropy ((r a/m a)*siteRate T q y (idx a))) ∧
    conditionalEntropy (S×ˢT) (fun uv => p uv.1*q uv.2) z (fun uv => (f uv.1,xb uv.1)) =
      (∑ a : A,r a*bitEntropy (siteRate T q y (idx a))) := by
  dsimp only
  let xb := fun u => x u (idx (f u))
  let z := fun uv : U×V => xb uv.1 && y uv.2 (idx (f uv.1))
  let Q := fun uv : U×V => p uv.1*q uv.2
  have hS (a : A) :
      fiberMass (S×ˢT) Q (fun uv => f uv.1) a = fiberMass S p f a := by
    rw [fiber_as_event, fiber_as_event]
    have hh := product_cells S T p q (fun u => f u=a) (fun _ => True)
    rw [event_true T q hq,mul_one] at hh
    simpa only [Q,and_true] using hh
  have hQ (a : A) :
      fiberMass ((S×ˢT).filter (fun uv => z uv=true)) Q (fun uv => f uv.1) a =
      fiberMass (S.filter (fun u => xb u=true)) p f a*siteRate T q y (idx a) := by
    rw [fiber_bit_as_event,fiber_bit_as_event,rate_as_event]
    rw [← product_cells S T p q (fun u => f u=a ∧ xb u=true) (fun v => y v (idx a)=true)]
    apply eventMass_congr
    intro uv _
    change (f uv.1=a ∧ (xb uv.1 && y uv.2 (idx (f uv.1)))=true) ↔ _
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨ha,hx,hy⟩
      exact ⟨⟨ha,hx⟩,by simpa only [ha] using hy⟩
    · rintro ⟨⟨ha,hx⟩,hy⟩
      exact ⟨ha,hx,by simpa only [ha] using hy⟩
  have hS' (a : A) (b : Bool) :
      fiberMass (S×ˢT) Q (fun uv => (f uv.1,xb uv.1)) (a,b) =
      fiberMass (S.filter (fun u => xb u=b)) p f a := by
    rw [fiber_as_event]
    unfold fiberMass eventMass
    rw [sum_filter,sum_filter,Finset.sum_product]
    apply sum_congr rfl
    intro u _
    by_cases h : f u=a <;> by_cases hb : xb u=b
    · simp only [Prod.mk.injEq,h,hb,and_self,if_true,Q,← mul_sum,hq,mul_one]
    · simp [h,hb]
    · simp [h,hb]
    · simp [h,hb]
  have hQtrue (a : A) :
      fiberMass ((S×ˢT).filter (fun uv => z uv=true)) Q (fun uv => (f uv.1,xb uv.1)) (a,true) =
      fiberMass ((S×ˢT).filter (fun uv => z uv=true)) Q (fun uv => f uv.1) a := by
    rw [fiber_bit_as_event,fiber_bit_as_event]
    apply eventMass_congr
    intro uv _
    simp only [z,Prod.mk.injEq,Bool.and_eq_true]
    tauto
  have hQfalse (a : A) :
      fiberMass ((S×ˢT).filter (fun uv => z uv=true)) Q (fun uv => (f uv.1,xb uv.1)) (a,false)=0 := by
    rw [fiber_bit_as_event]
    unfold eventMass
    apply sum_eq_zero
    intro uv _
    cases h : xb uv.1 <;> simp [z,h]
  constructor
  · unfold conditionalEntropy
    apply sum_congr rfl
    intro a _
    change fiberMass (S×ˢT) Q (fun uv => f uv.1) a*bitEntropy
      (fiberMass ((S×ˢT).filter (fun uv => z uv=true)) Q (fun uv => f uv.1) a /
      fiberMass (S×ˢT) Q (fun uv => f uv.1) a) = _
    rw [hS,hQ]
    congr 2 <;> ring
  · unfold conditionalEntropy
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    change (∑ b : Bool,fiberMass (S×ˢT) Q (fun uv => (f uv.1,xb uv.1)) (a,b)*
      bitEntropy (fiberMass ((S×ˢT).filter (fun uv => z uv=true)) Q (fun uv => (f uv.1,xb uv.1)) (a,b)/
        fiberMass (S×ˢT) Q (fun uv => (f uv.1,xb uv.1)) (a,b)))=_
    rw [Fintype.sum_bool,hQfalse,zero_div,local_bit_zero_entropy,mul_zero,add_zero,hQtrue,hQ,hS']
    let R := fiberMass (S.filter (fun u => xb u=true)) p f a
    let V := siteRate T q y (idx a)
    change R*bitEntropy (R*V/R)=R*bitEntropy V
    by_cases h : R=0
    · simp [h]
    · congr 2
      field_simp

end
end FranklV10MaskedInfoLocal
#print axioms FranklV10MaskedInfoLocal.selected_bit_entropies
