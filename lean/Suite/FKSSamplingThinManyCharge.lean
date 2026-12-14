import Suite.FKSSamplingThinFillPrimitivesCharge

namespace LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5000000
variable {E : Type} [DecidableEq E]

def samplingMarginalCharged (e : E) : List (Atom E)→SamplingScalarTrace ℚ
  | [] => ⟨0,0,[0]⟩
  | a::L =>
    let S := samplingMarginalCharged e L
    let M := (if e∈a.2 then a.1 else 0)+S.value
    ⟨M,1+S.ratOps,M::S.amounts⟩

theorem sampling_marginal_charged_result (e : E) (L : List (Atom E)) :
    (samplingMarginalCharged e L).value=marginal e L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [samplingMarginalCharged,marginal,ih]

theorem sampling_marginal_charged_budget (e : E) (L : List (Atom E)) :
    (samplingMarginalCharged e L).ratOps=L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [samplingMarginalCharged,ih,Nat.add_comm]

theorem sampling_marginal_charged_width (e : E) (L : List (Atom E)) (D : ℕ)
    (hL : ∀ a∈L,denominatorGrid D a.1 ∧ 0≤a.1) :
    ∀ q∈(samplingMarginalCharged e L).amounts,denominatorGrid D q ∧ 0≤q ∧ q≤total L := by
  induction L with
  | nil => simp [samplingMarginalCharged,total,denominatorGrid_zero]
  | cons a L ih =>
    let S := samplingMarginalCharged e L
    let w := if e∈a.2 then a.1 else 0
    have ha := hL a List.mem_cons_self
    have hRest := ih (fun a ha=>hL a (List.mem_cons_of_mem _ ha))
    have hOwn : S.value∈S.amounts := by
      cases L <;> simp [S,samplingMarginalCharged]
    have hS := hRest S.value hOwn
    have hW0 : 0≤w := ite_nonneg ha.2 le_rfl
    have hW1 : w≤a.1 := by unfold w; split <;> simp [ha.2]
    have hWg : denominatorGrid D w := by
      unfold w
      split
      · exact ha.1
      · exact denominatorGrid_zero D
    intro q hq
    change q∈(w+S.value)::S.amounts at hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨denominatorGrid_add hWg hS.1,add_nonneg hW0 hS.2.1,
        add_le_add hW1 hS.2.2⟩
    · obtain ⟨hG,h0,hTot⟩ := hRest q hq
      exact ⟨hG,h0,hTot.trans (le_add_of_nonneg_left ha.2)⟩

/-- Actual thinMany trace: one marginal scan, one demand subtraction,
and the literal rational branch operations of thin per visited label.
Reading prescribed targets is outside this charge. -/
def samplingThinManyCharged (y : E→ℚ) : List E→List (Atom E)→SamplingScalarTrace (List (Atom E))
  | [],L => ⟨L,0,[]⟩
  | e::es,L =>
    let M := samplingMarginalCharged e L
    let T := samplingThinCharged e L (M.value-y e)
    let S := samplingThinManyCharged y es T.value
    ⟨S.value,M.ratOps+1+T.ratOps+S.ratOps,M.amounts++(y e::T.amounts)++S.amounts⟩

theorem sampling_thin_many_charged_result (y : E→ℚ) (labels : List E) (L : List (Atom E)) :
    (samplingThinManyCharged y labels L).value=thinMany y labels L := by
  induction labels generalizing L with
  | nil => rfl
  | cons e es ih =>
    simp only [samplingThinManyCharged,thinMany,sampling_marginal_charged_result,sampling_thin_charged_result,ih]

private theorem sampling_thin_length_static (e : E) (L : List (Atom E)) (R : ℚ) :
    (thin e L R).length≤L.length+1 := by
  induction L generalizing R with
  | nil => simp [thin]
  | cons a L ih =>
    by_cases he : e∈a.2 <;> by_cases H : R≤a.1 <;> simp only [thin,he,H,if_true,if_false,List.length_cons] <;>
      have hL := ih R <;> have hR := ih (R-a.1) <;> omega

theorem sampling_thin_many_charged_budget (y : E→ℚ) (labels : List E) (L : List (Atom E)) :
    (samplingThinManyCharged y labels L).ratOps≤labels.length*(3*(L.length+labels.length)+1) := by
  induction labels generalizing L with
  | nil => simp [samplingThinManyCharged]
  | cons e es ih =>
    let T := samplingThinCharged e L (marginal e L-y e)
    have hT : T.ratOps≤2*L.length := sampling_thin_charged_budget _ _ _
    have hLen : T.value.length≤L.length+1 := by
      unfold T
      rw [sampling_thin_charged_result]
      exact sampling_thin_length_static _ _ _
    have hS := ih T.value
    let C := 3*(L.length+(e::es).length)+1
    have hStep : L.length+1+T.ratOps≤C := by unfold C; simp only [List.length_cons]; omega
    have hRem : (samplingThinManyCharged y es T.value).ratOps≤es.length*C := by
      apply hS.trans
      apply Nat.mul_le_mul_left
      unfold C
      simp only [List.length_cons]
      omega
    simp only [samplingThinManyCharged,sampling_marginal_charged_result,sampling_marginal_charged_budget,
      List.length_cons]
    change L.length+1+T.ratOps+(samplingThinManyCharged y es T.value).ratOps≤(es.length+1)*C
    rw [Nat.succ_mul]
    exact (Nat.add_le_add hStep hRem).trans (Nat.add_comm C _).le

#print axioms sampling_marginal_charged_width
#print axioms sampling_thin_many_charged_result
#print axioms sampling_thin_many_charged_budget
end LeanSuite.SamplingThinning
