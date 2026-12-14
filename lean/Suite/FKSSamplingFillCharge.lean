import Suite.FKSSamplingThinManyCharge
import Suite.FKSSamplingPlaneRationalFill

namespace LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4700000
variable {E : Type} [LinearOrder E]

theorem sampling_take_mass_right_length (R : ℚ) (L : List (Atom E)) :
    (takeMass R L).2.length≤L.length := by
  induction L generalizing R with
  | nil => simp [takeMass]
  | cons a L ih =>
    by_cases H : R≤a.1
    · simp [takeMass,H]
    · simp only [takeMass,if_neg H,List.length_cons]
      exact (ih _).trans (by omega)

def samplingFillFreeCharged : List (E×ℚ)→List (Atom E)→SamplingScalarTrace (List (Atom E))
  | [],L => ⟨L,0,[]⟩
  | (e,R)::es,L =>
    let T := samplingTakeMassCharged R L
    let S := samplingFillFreeCharged es T.value.2
    ⟨T.value.1.map (insertInAtom e)++S.value,T.ratOps+S.ratOps,T.amounts++S.amounts⟩

theorem sampling_fill_free_charged_result (requests : List (E×ℚ)) (L : List (Atom E)) :
    (samplingFillFreeCharged requests L).value=fillFree requests L := by
  induction requests generalizing L with
  | nil => rfl
  | cons q Q ih =>
    rcases q with ⟨e,R⟩
    simp only [samplingFillFreeCharged,fillFree,sampling_take_mass_charged_result,ih]

theorem sampling_fill_free_charged_budget (requests : List (E×ℚ)) (L : List (Atom E)) :
    (samplingFillFreeCharged requests L).ratOps≤requests.length*(2*L.length) := by
  induction requests generalizing L with
  | nil => simp [samplingFillFreeCharged]
  | cons q Q ih =>
    rcases q with ⟨e,R⟩
    let P := samplingTakeMassCharged R L
    have hPL : P.value.2.length≤L.length := by
      unfold P
      rw [sampling_take_mass_charged_result]
      exact sampling_take_mass_right_length _ _
    have hP : P.ratOps≤2*L.length := sampling_take_mass_charged_budget _ _
    have hQ :=
      (ih P.value.2).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPL))
    change P.ratOps+(samplingFillFreeCharged Q P.value.2).ratOps≤(Q.length+1)*(2*L.length)
    rw [Nat.succ_mul]
    exact (Nat.add_le_add hP hQ).trans (Nat.add_comm _ _).le

/-- Literal final fill phase, accounting both the base marginal
computation for requests and the prefix-subtraction passes. -/
def samplingFillPlaneRemainderCharged (S : Finset E) (y : E→ℚ) (base free : List (Atom E)) :
    SamplingScalarTrace (List (Atom E)) :=
  let keys := S.sort (·≤·)
  let observes := keys.map (fun e=>(e,samplingMarginalCharged e base))
  let req := observes.map (fun a=>(a.1,y a.1-a.2.value))
  let F := samplingFillFreeCharged req free
  ⟨base++F.value, (observes.map (fun a=>a.2.ratOps+1)).sum+F.ratOps,
    (observes.flatMap (fun a=>a.2.amounts))++F.amounts⟩

theorem sampling_fill_plane_remainder_charged_result (S : Finset E) (y : E→ℚ)
    (base free : List (Atom E)) :
    (samplingFillPlaneRemainderCharged S y base free).value=fillPlaneRemainder S y base free := by
  simp only [samplingFillPlaneRemainderCharged,fillPlaneRemainder,sampling_fill_free_charged_result,
    List.map_map,Function.comp_def,sampling_marginal_charged_result]

theorem sampling_fill_plane_remainder_charged_budget (S : Finset E) (y : E→ℚ)
    (base free : List (Atom E)) :
    (samplingFillPlaneRemainderCharged S y base free).ratOps≤
      S.card*(base.length+1)+S.card*(2*free.length) := by
  let keys := S.sort (·≤·)
  let obs := keys.map (fun e=>(e,samplingMarginalCharged e base))
  let req := obs.map (fun a=>(a.1,y a.1-a.2.value))
  have hL : req.length=S.card := by simp [req,obs,keys]
  have hBudget := sampling_fill_free_charged_budget req free
  rw [hL] at hBudget
  change (obs.map (fun a=>a.2.ratOps+1)).sum+(samplingFillFreeCharged req free).ratOps≤_
  apply Nat.add_le_add _ hBudget
  unfold obs
  rw [List.map_map]
  simp only [Function.comp_def,sampling_marginal_charged_budget]
  have H (K : List E) : (K.map (fun _=>base.length+1)).sum=K.length*(base.length+1) := by
    induction K with
    | nil => simp
    | cons e K ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  rw [H]
  simp [keys]

#print axioms sampling_fill_plane_remainder_charged_result
#print axioms sampling_fill_plane_remainder_charged_budget
end LeanSuite.SamplingThinning
