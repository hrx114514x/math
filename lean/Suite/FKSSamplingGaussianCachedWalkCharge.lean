import Suite.FKSSamplingGaussianCachedDecomposition

namespace FKS
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
variable {I E V : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]
  [DecidableEq V] [Fintype V]

/-- The charged walk executes cached elimination once per genuine
visited face. Charges here count its Gaussian stage, not its boundary
candidate scan or other FKS stages. -/
def samplingExecWalkCachedCharged (rows : List I) (cols : List E) (A : I→E→ℚ) (b : I→ℚ) :
    ℕ→(E→ℚ)→Option (E→ℚ)×ℕ
  | 0,_ => (none,0)
  | n+1,x =>
    let G := samplingExecNullCached cols cols (samplingExecTight rows A b x)
    match G.1 with
    | none => (some x,G.2)
    | some d =>
      match samplingExecBoundary rows A b x d with
      | none => (none,G.2)
      | some (_,u) =>
        let R := samplingExecWalkCachedCharged rows cols A b n (samplingGaussianCache cols (fun e=>x e+u*d e))
        (R.1,G.2+R.2)

theorem sampling_exec_walk_cached_charged_result (rows : List I) (cols : List E)
    (A : I→E→ℚ) (b : I→ℚ) (n : ℕ) (x : E→ℚ) :
    (samplingExecWalkCachedCharged rows cols A b n x).1=samplingExecWalkCached rows cols A b n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases H : (samplingExecNullCached cols cols (samplingExecTight rows A b x)).1 with
    | none => simp only [samplingExecWalkCachedCharged,samplingExecWalkCached,H]
    | some d =>
      cases K : samplingExecBoundary rows A b x d with
      | none => simp only [samplingExecWalkCachedCharged,samplingExecWalkCached,H,K]
      | some v =>
        rcases v with ⟨j,u⟩
        simp only [samplingExecWalkCachedCharged,samplingExecWalkCached,H,K,ih]

theorem sampling_exec_walk_cached_gaussian_charge (rows : List I) (cols : List E)
    (A : I→E→ℚ) (b : I→ℚ) (n : ℕ) (x : E→ℚ) :
    (samplingExecWalkCachedCharged rows cols A b n x).2≤
      n*(cols.length*samplingGaussianLevelBudget rows.length cols.length (Fintype.card E)) := by
  let C := cols.length*samplingGaussianLevelBudget rows.length cols.length (Fintype.card E)
  induction n generalizing x with
  | zero => simp [samplingExecWalkCachedCharged]
  | succ n ih =>
    let R := samplingExecTight rows A b x
    have hL : R.length≤rows.length := by
      unfold R samplingExecTight
      rw [List.length_map]
      exact List.length_filter_le _ _
    have hBudget : samplingGaussianLevelBudget R.length cols.length (Fintype.card E)≤
        samplingGaussianLevelBudget rows.length cols.length (Fintype.card E) := by
      unfold samplingGaussianLevelBudget
      have H := Nat.mul_le_mul_right (3*cols.length+1) hL
      omega
    have H := (sampling_exec_null_cached_work cols cols R).trans (Nat.mul_le_mul_left _ hBudget)
    change (samplingExecNullCached cols cols R).2≤C at H
    simp only [samplingExecWalkCachedCharged,Nat.succ_mul]
    change _≤n*C+C
    split
    · exact H.trans (Nat.le_add_left _ _)
    · rename_i d hD
      split
      · exact H.trans (Nat.le_add_left _ _)
      · rename_i j u hU
        have hIH : (samplingExecWalkCachedCharged rows cols A b n
            (samplingGaussianCache cols (fun e=>x e+u*d e))).2≤n*C := ih _
        exact (Nat.add_le_add H hIH).trans (Nat.add_comm C (n*C)).le

/-- Charged basic decomposition. The final law is identical; the paired
natural counts only the materialized Gaussian scalar-Arithmetic charges. -/
def samplingExecBasicDecomposeCachedCharged (rows : List I) (cols : List E)
    (A : I→E→ℚ) (b : I→ℚ) : ℕ→(E→ℚ)→Option (List ((E→ℚ)×ℚ))×ℕ
  | 0,_ => (none,0)
  | n+1,x =>
    let W := samplingExecWalkCachedCharged rows cols A b (cols.length+1) x
    match W.1 with
    | none => (none,W.2)
    | some y =>
      if cols.all (fun e=>decide (x e=y e)) then (some [(y,1)],W.2)
      else
        let d := samplingGaussianCache cols (fun e=>x e-y e)
        match samplingExecBoundary rows A b x d with
        | none => (none,W.2)
        | some (_,u) =>
          let z := samplingGaussianCache cols (fun e=>x e+u*d e)
          let α := u/(1+u)
          let γ := 1/(1+u)
          let R := samplingExecBasicDecomposeCachedCharged rows cols A b n z
          (R.1.map (fun L=>(y,α)::L.map (fun v=>(v.1,γ*v.2))),W.2+R.2)

theorem sampling_exec_basic_decompose_cached_charged_result (rows : List I) (cols : List E)
    (A : I→E→ℚ) (b : I→ℚ) (n : ℕ) (x : E→ℚ) :
    (samplingExecBasicDecomposeCachedCharged rows cols A b n x).1=
      samplingExecBasicDecomposeCached rows cols A b n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have H0 := sampling_exec_walk_cached_charged_result rows cols A b (cols.length+1) x
    cases H : (samplingExecWalkCachedCharged rows cols A b (cols.length+1) x).1 with
    | none =>
      have H' : samplingExecWalkCached rows cols A b (cols.length+1) x=none := H0.symm.trans H
      simp only [samplingExecBasicDecomposeCachedCharged,samplingExecBasicDecomposeCached,H,H']
    | some y =>
      have H' : samplingExecWalkCached rows cols A b (cols.length+1) x=some y := H0.symm.trans H
      by_cases K : (cols.all (fun e=>decide (x e=y e)))=true
      · simp only [samplingExecBasicDecomposeCachedCharged,samplingExecBasicDecomposeCached,H,H',if_pos K]
      · cases J : samplingExecBoundary rows A b x (samplingGaussianCache cols (fun e=>x e-y e)) with
        | none =>
          simp only [samplingExecBasicDecomposeCachedCharged,samplingExecBasicDecomposeCached,H,H',if_neg K,J]
        | some v =>
          rcases v with ⟨j,u⟩
          simp only [samplingExecBasicDecomposeCachedCharged,samplingExecBasicDecomposeCached,H,H',if_neg K,J,ih]

theorem sampling_exec_basic_decompose_cached_gaussian_charge (rows : List I) (cols : List E)
    (A : I→E→ℚ) (b : I→ℚ) (n : ℕ) (x : E→ℚ) :
    (samplingExecBasicDecomposeCachedCharged rows cols A b n x).2≤n*((cols.length+1)*
      (cols.length*samplingGaussianLevelBudget rows.length cols.length (Fintype.card E))) := by
  let C := (cols.length+1)*(cols.length*samplingGaussianLevelBudget rows.length cols.length (Fintype.card E))
  induction n generalizing x with
  | zero => simp [samplingExecBasicDecomposeCachedCharged]
  | succ n ih =>
    have H : (samplingExecWalkCachedCharged rows cols A b (cols.length+1) x).2≤C :=
      sampling_exec_walk_cached_gaussian_charge rows cols A b (cols.length+1) x
    change _≤(n+1)*C
    rw [Nat.succ_mul]
    simp only [samplingExecBasicDecomposeCachedCharged]
    split
    · exact H.trans (Nat.le_add_left _ _)
    · split
      · exact H.trans (Nat.le_add_left _ _)
      · split
        · exact H.trans (Nat.le_add_left _ _)
        · have hi : ∀ z,(samplingExecBasicDecomposeCachedCharged rows cols A b n z).2≤n*C := ih
          apply le_trans (Nat.add_le_add H (hi _))
          exact (Nat.add_comm C (n*C)).le

#print axioms sampling_exec_basic_decompose_cached_gaussian_charge
end FKS
