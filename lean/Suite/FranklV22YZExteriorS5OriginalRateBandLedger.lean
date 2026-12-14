import Suite.FranklV22YZExteriorS5OriginalRatePhysicalWeightedCell

namespace FranklV22YZExteriorS5OriginalRateHellinger
open Real Set Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalOverflowBudget
open FranklV22YZExteriorActualMarkedFactorCharge (nextPair)
open FranklV22YZExteriorActualMarkedReferenceLaw
open FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower (event_mono event_nonneg)
open FranklV22YZExteriorActualMarkedMoments
open FranklV22YZLateS30RawPayments (finiteKL finiteKL_nonnegative countReceiptInfo)
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

private theorem supported_fibre_mass_le {S C F : Type*} [Fintype S]
    (p : S→ℝ) (p0 : ∀ s,0≤p s)
    (fine : S→F) (coarse : S→C) (down : F→C)
    (R : ∀ s,coarse s=down (fine s)) (f : F) :
    commonMass p fine f≤commonMass p coarse (down f) := by
  change oneReturnEvent p (fun s=>fine s=f)≤oneReturnEvent p (fun s=>coarse s=down f)
  exact event_mono p p0 _ _ (fun s E=>(R s).trans (congrArg down E))

private theorem supported_weighted_category_KL_nonnegative
    {S C F I : Type*} [Fintype S] [Fintype C] [Fintype F] [Fintype I]
    (p : S→ℝ) (p0 : ∀ s,0≤p s) (p1 : ∑ s,p s=1)
    (fine : S→F) (coarse : S→C) (down : F→C)
    (R : ∀ s,coarse s=down (fine s)) (d : S) (cat : S→I) (f : F) :
    0≤commonMass p fine f*finiteKL (categoryLaw p fine d cat f)
        (categoryLaw p coarse d cat (down f)) := by
  have A := common_law_exact_factor p fine d p0 p1
  have B := common_law_exact_factor p coarse d p0 p1
  rcases eq_or_lt_of_le (A.1 f) with Z | Z
  · simp [←Z]
  · refine mul_nonneg Z.le (finiteKL_nonnegative _ _ ?_ ?_ ?_ ?_ ?_)
    · intro i; exact event_nonneg _ (A.2.2.1 f) _
    · intro i; exact event_nonneg _ (B.2.2.1 (down f)) _
    · exact categoryLaw_normalized p p0 p1 fine d cat f
    · exact categoryLaw_normalized p p0 p1 coarse d cat (down f)
    · intro i L
      obtain ⟨s,S,E⟩ := (categoryLaw_positive_iff p p0 p1 fine d cat f i).mp L
      obtain ⟨V,W⟩ := (positive_common_support p p0 p1 fine d Z s).mp E
      have C0 := Z.trans_le (supported_fibre_mass_le p p0 fine coarse down R f)
      exact (categoryLaw_positive_iff p p0 p1 coarse d cat (down f) i).mpr
        ⟨s,S,(positive_common_support p p0 p1 coarse d C0 s).mpr ⟨(R s).trans (congrArg down V),W⟩⟩

/-- Aggregate original-rate beta minus the whole physical ν charge, bounded
by the exact finer-receipt gated Gram. All baseline cells are physical;
nonselected cells cost no initial beta, and unused KL may be discarded. -/
theorem actual_original_rate_band_paid {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A)
    (i : Fin N) (B : P→P→Prop) (K : ℝ) (K0 : 0≤K) :
    let w : A×A→ℝ := fun z=>p z.1*p z.2
    let om := fun z=> !(X z i)
    let C := ownUnionReceipt pre om
    let F := physicalFine H X pre
    let x := fun a=>forecast p pre om a
    let V := fun f=>categoryLaw w F d (nextPair om) f
    (∀ a b,B a b→ x a∈Ioo (0:ℝ) 1 ∧ x b∈Ioo (0:ℝ) 1 ∧
      √(x b*(1-x a)/(1-x a*x b))/√(x a*(1-x b)/(1-x a*x b))≤K ∧
      √(x a*(1-x b)/(1-x a*x b))/√(x b*(1-x a)/(1-x a*x b))≤K) →
    (∑ c : P×P×Bool,if c.2.2=true ∧ B c.1 c.2.1 then
       (prefixMass p pre c.1*prefixMass p pre c.2.1)*
         √(x c.1*(1-x c.1)*x c.2.1*(1-x c.2.1)) else 0) -
       K*physicalν p pre H X d i ≤
      ∑ f,if f.1.2 i then commonMass w F f*(√(V f (true,false))*√(V f (false,true))) else 0 := by
  classical
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let om := fun z=> !(X z i)
  let C := ownUnionReceipt pre om
  let F := physicalFine H X pre
  let t := physicalDown (P:=P) (M:=M) i
  let x := fun a=>forecast p pre om a
  let V := fun f=>categoryLaw w F d (nextPair om) f
  let Q := fun c=>categoryLaw w C d (nextPair om) c
  let m := commonMass w F
  let β := fun c : P×P×Bool=>if c.2.2=true ∧ B c.1 c.2.1 then
    (prefixMass p pre c.1*prefixMass p pre c.2.1)*√(x c.1*(1-x c.1)*x c.2.1*(1-x c.2.1)) else 0
  let g := fun f=>m f*(√(V f (true,false))*√(V f (false,true)))
  let ν := fun f=>m f*finiteKL (V f) (Q (t f))
  let γ := fun f=>if (t f).2.2 then g f else 0
  intro Band
  have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 _) (p0 _)
  have W1 : ∑ z,w z=1 := om_pair_law_normalized p p1
  have K1 (f : PhysicalReceipt M N × (P×P)) : 0≤ν f :=
    supported_weighted_category_KL_nonnegative w W0 W1 F C t (physicalDown_exact H X pre i) d (nextPair om) f
  have G0 (f : PhysicalReceipt M N × (P×P)) : 0≤g f :=
    mul_nonneg ((common_law_exact_factor w F d W0 W1).1 f)
      (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  have G1 (f : PhysicalReceipt M N × (P×P)) : 0≤γ f := by
    unfold γ
    split
    · exact G0 f
    · exact le_rfl
  have A (c : P×P×Bool) :
      β c-K*(∑ f,if t f=c then ν f else 0)≤∑ f,if t f=c then γ f else 0 := by
    rcases c with ⟨a,b,k⟩
    by_cases Active : k=true ∧ B a b
    · obtain ⟨Ek,B0⟩ := Active
      subst k
      have R := Band a b B0
      have Eq (f : PhysicalReceipt M N × (P×P)) :
          (if t f=(a,b,true) then γ f else 0)=(if t f=(a,b,true) then g f else 0) := by
        by_cases H : t f=(a,b,true)
        · simp [γ,H]
        · simp [H]
      simp_rw [Eq]
      by_cases Cpos : 0<commonMass w C (a,b,true)
      · have L := actual_rate_lower_original_weighted_cell p p0 p1 pre H X d i a b K
          Cpos R.1 R.2.1 R.2.2.1 R.2.2.2
        dsimp only at L
        have Z (f : PhysicalReceipt M N × (P×P)) :
            (if t f=(a,b,true) then ν f else 0)=
              (if t f=(a,b,true) then m f*finiteKL (V f) (Q (a,b,true)) else 0) := by
          by_cases E : t f=(a,b,true) <;> simp [ν,E]
        simp_rw [Z]
        simpa [β,B0,g,sourceRateFibreSum] using L
      · have F0 := (common_law_exact_factor w C d W0 W1).1 (a,b,true)
        have Czero : commonMass w C (a,b,true)=0 := le_antisymm (le_of_not_gt Cpos) F0
        have M0 := actual_rate_original_present_history_mass p p0 pre om a b
        change commonMass w C (a,b,true)=(prefixMass p pre a*prefixMass p pre b)*(1-x a*x b) at M0
        have Hxy : x a*x b<1 := (mul_lt_mul_of_pos_right R.1.2 R.2.1.1).trans_le (by simpa using R.2.1.2.le)
        have E : prefixMass p pre a*prefixMass p pre b=0 := by
          have T := M0.symm.trans Czero
          exact (mul_eq_zero.mp T).resolve_right (sub_pos.mpr Hxy).ne'
        have β0 : β (a,b,true)=0 := by simp [β,B0,E]
        rw [β0,zero_sub]
        exact (neg_nonpos.mpr (mul_nonneg K0 (sum_nonneg fun f _=>by split <;> first | exact K1 f | exact le_rfl))).trans
          (sum_nonneg fun f _=>by split <;> first | exact G0 f | exact le_rfl)
    · have β0 : β (a,b,k)=0 := by simpa [β] using (if_neg Active :
          (if k=true ∧ B a b then (prefixMass p pre a*prefixMass p pre b)*
             √(x a*(1-x a)*x b*(1-x b)) else 0)=0)
      rw [β0,zero_sub]
      exact (neg_nonpos.mpr (mul_nonneg K0 (sum_nonneg fun f _=>by split <;> first | exact K1 f | exact le_rfl))).trans
        (sum_nonneg fun f _=>by split <;> first | exact G1 f | exact le_rfl)
  have Fubini (z : (PhysicalReceipt M N × (P×P))→ℝ) :
      (∑ c : P×P×Bool,∑ f,if t f=c then z f else 0)=∑ f,z f := by
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    rw [sum_eq_single (t f)]
    · simp
    · intro c _ E
      simp [Ne.symm E]
    · simp
  have W := sum_le_sum (s:=univ) (fun c _=>A c)
  rw [sum_sub_distrib,←mul_sum,Fubini ν,Fubini γ] at W
  exact W

end FranklV22YZExteriorS5OriginalRateHellinger
#print axioms FranklV22YZExteriorS5OriginalRateHellinger.actual_original_rate_band_paid
