import Suite.FKSSamplingTakeMass

namespace LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4800000
variable {E : Type} [DecidableEq E]

structure SamplingScalarTrace (S : Type) where
  value : S
  ratOps : ℕ
  amounts : List ℚ

/-- Exact thinning with the same recursion and branch tests as thin.
The observed scalar values include all requested, remainder and split
masses. A rational comparison and a subtraction are charged in a hit. -/
def samplingThinCharged (e : E) : List (Atom E)→ℚ→SamplingScalarTrace (List (Atom E))
  | [],R => ⟨[],0,[R]⟩
  | a::L,R =>
    if e∈a.2 then
      if R≤a.1 then ⟨(a.1-R,a.2)::(R,a.2.erase e)::L,2,[R,a.1-R]⟩
      else
        let Q := samplingThinCharged e L (R-a.1)
        ⟨(a.1,a.2.erase e)::Q.value,2+Q.ratOps,R::Q.amounts⟩
    else
      let Q := samplingThinCharged e L R
      ⟨a::Q.value,Q.ratOps,Q.amounts⟩

theorem sampling_thin_charged_result (e : E) (L : List (Atom E)) (R : ℚ) :
    (samplingThinCharged e L R).value=thin e L R := by
  induction L generalizing R with
  | nil => rfl
  | cons a L ih =>
    by_cases h : e∈a.2
    · by_cases H : R≤a.1
      · simp only [samplingThinCharged,thin,if_pos h,if_pos H]
      · simp only [samplingThinCharged,thin,if_pos h,if_neg H,ih]
    · simp only [samplingThinCharged,thin,if_neg h,ih]

theorem sampling_thin_charged_budget (e : E) (L : List (Atom E)) (R : ℚ) :
    (samplingThinCharged e L R).ratOps≤2*L.length := by
  induction L generalizing R with
  | nil => simp [samplingThinCharged]
  | cons a L ih =>
    by_cases h : e∈a.2 <;> by_cases H : R≤a.1 <;>
      simp only [samplingThinCharged,h,H,if_true,if_false,List.length_cons] <;>
      have hL := ih R <;> have hR := ih (R-a.1) <;> omega

theorem sampling_thin_charged_width (e : E) (L : List (Atom E)) (R : ℚ) (D : ℕ)
    (hL : ∀ a∈L,denominatorGrid D a.1 ∧ 0≤a.1 ∧ a.1≤1)
    (hR : denominatorGrid D R ∧ 0≤R ∧ R≤1) :
    ∀ q∈(samplingThinCharged e L R).amounts,denominatorGrid D q ∧ 0≤q ∧ q≤1 := by
  induction L generalizing R with
  | nil =>
    intro q hq
    have H : q=R := by simpa [samplingThinCharged] using hq
    exact H.symm ▸ hR
  | cons a L ih =>
    have hA := hL a List.mem_cons_self
    have hTail (b : Atom E) (hb : b∈L) := hL b (List.mem_cons_of_mem a hb)
    by_cases he : e∈a.2
    · by_cases h : R≤a.1
      · intro q hq
        simp only [samplingThinCharged,if_pos he,if_pos h,List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl
        · exact hR
        · exact ⟨denominatorGrid_sub hA.1 hR.1,sub_nonneg.mpr h,
            (sub_le_self _ hR.2.1).trans hA.2.2⟩
      · intro q hq
        simp only [samplingThinCharged,if_pos he,if_neg h,List.mem_cons] at hq
        rcases hq with rfl|hq
        · exact hR
        · exact ih _ hTail ⟨denominatorGrid_sub hR.1 hA.1,sub_nonneg.mpr (le_of_not_ge h),
            (sub_le_self _ hA.2.1).trans hR.2.2⟩ _ hq
    · simpa only [samplingThinCharged,if_neg he] using ih R hTail hR

/-- Exact prefix removal used by singleton and near-plane restoration. -/
def samplingTakeMassCharged : ℚ→List (Atom E)→SamplingScalarTrace (List (Atom E)×List (Atom E))
  | R,[] => ⟨([],[]),0,[R]⟩
  | R,a::L =>
    if R≤a.1 then ⟨([(R,a.2)],(a.1-R,a.2)::L),2,[R,a.1-R]⟩
    else
      let Q := samplingTakeMassCharged (R-a.1) L
      ⟨(a::Q.value.1,Q.value.2),2+Q.ratOps,R::Q.amounts⟩

theorem sampling_take_mass_charged_result (R : ℚ) (L : List (Atom E)) :
    (samplingTakeMassCharged R L).value=takeMass R L := by
  induction L generalizing R with
  | nil => rfl
  | cons a L ih =>
    by_cases H : R≤a.1
    · simp only [samplingTakeMassCharged,takeMass,if_pos H]
    · simp only [samplingTakeMassCharged,takeMass,if_neg H,ih]

theorem sampling_take_mass_charged_budget (R : ℚ) (L : List (Atom E)) :
    (samplingTakeMassCharged R L).ratOps≤2*L.length := by
  induction L generalizing R with
  | nil => simp [samplingTakeMassCharged]
  | cons a L ih =>
    by_cases H : R≤a.1 <;>
      simp only [samplingTakeMassCharged,H,if_true,if_false,List.length_cons] <;>
      have hR := ih (R-a.1) <;> omega

theorem sampling_take_mass_charged_width (R : ℚ) (L : List (Atom E)) (D : ℕ)
    (hL : ∀ a∈L,denominatorGrid D a.1 ∧ 0≤a.1 ∧ a.1≤1)
    (hR : denominatorGrid D R ∧ 0≤R ∧ R≤1) :
    ∀ q∈(samplingTakeMassCharged R L).amounts,denominatorGrid D q ∧ 0≤q ∧ q≤1 := by
  induction L generalizing R with
  | nil =>
    intro q hq
    have H : q=R := by simpa [samplingTakeMassCharged] using hq
    exact H.symm ▸ hR
  | cons a L ih =>
    have hA := hL a List.mem_cons_self
    have hTail (b : Atom E) (hb : b∈L) := hL b (List.mem_cons_of_mem a hb)
    by_cases h : R≤a.1
    · intro q hq
      simp only [samplingTakeMassCharged,if_pos h,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl
      · exact hR
      · exact ⟨denominatorGrid_sub hA.1 hR.1,sub_nonneg.mpr h,
          (sub_le_self _ hR.2.1).trans hA.2.2⟩
    · intro q hq
      simp only [samplingTakeMassCharged,if_neg h,List.mem_cons] at hq
      rcases hq with rfl|hq
      · exact hR
      · exact ih _ hTail ⟨denominatorGrid_sub hR.1 hA.1,sub_nonneg.mpr (le_of_not_ge h),
          (sub_le_self _ hA.2.1).trans hR.2.2⟩ _ hq

#print axioms sampling_thin_charged_result
#print axioms sampling_thin_charged_budget
#print axioms sampling_thin_charged_width
#print axioms sampling_take_mass_charged_width
end LeanSuite.SamplingThinning
