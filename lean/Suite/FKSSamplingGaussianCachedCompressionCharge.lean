import Suite.FKSSamplingGaussianCachedCompression

namespace FKS
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
variable {E : Type} [DecidableEq E] [Fintype E]

def samplingGaussianCircuitCharge {k : ℕ} (cols : List E) (M : Fin k→Finset E) : ℕ :=
  (samplingExecNullCached (List.finRange k) (List.finRange k)
    ((fun _ : Fin k=>(1:ℚ))::cols.map (fun e j=>if e∈M j then 1 else 0))).2

theorem sampling_gaussian_circuit_charge_bound {k : ℕ} (cols : List E) (M : Fin k→Finset E) :
    samplingGaussianCircuitCharge cols M ≤ k*samplingGaussianLevelBudget (cols.length+1) k k := by
  unfold samplingGaussianCircuitCharge
  simpa only [List.length_finRange,List.length_cons,List.length_map,Fintype.card_fin] using
    sampling_exec_null_cached_work (List.finRange k) (List.finRange k)
      ((fun _ : Fin k=>(1:ℚ))::cols.map (fun e j=>if e∈M j then 1 else 0))

def samplingGaussianCompressionPrefixCharge (cols : List E) (L : List (SamplingAtom E)) : ℕ :=
  let A := L.take (Fintype.card E+2)
  samplingGaussianCircuitCharge cols (fun j : Fin A.length=>(A.get j).2)

/-- Only actual prefixes reached by the executable compression are
charged. The counted phase is Gaussian elimination, not ticket reading,
thinning, or the linear ratio scan. -/
def samplingExecCompressCachedCharged (cols : List E) :
    ℕ→List (SamplingAtom E)→Option (List (SamplingAtom E)×ℕ)×ℕ
  | 0,_ => (none,0)
  | n+1,L =>
    if L.length≤Fintype.card E+1 then (some (L,1),0)
    else
      let K := samplingGaussianCompressionPrefixCharge cols L
      match samplingExecCompressPrefixCached cols L with
      | none => (none,K)
      | some (R,p) =>
        let S := samplingExecCompressCachedCharged cols n R
        (S.1.map (fun d=>(d.1,p*d.2)),K+S.2)

theorem sampling_exec_compress_cached_charged_result (cols : List E) (n : ℕ)
    (L : List (SamplingAtom E)) :
    (samplingExecCompressCachedCharged cols n L).1=samplingExecCompressCached cols n L := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    by_cases H : L.length≤Fintype.card E+1
    · simp only [samplingExecCompressCachedCharged,samplingExecCompressCached,if_pos H]
    · cases J : samplingExecCompressPrefixCached cols L with
      | none => simp only [samplingExecCompressCachedCharged,samplingExecCompressCached,if_neg H,J]; rfl
      | some v =>
        rcases v with ⟨R,p⟩
        simp only [samplingExecCompressCachedCharged,samplingExecCompressCached,if_neg H,J,ih]
        change Option.map (fun d=> (d.1,p*d.2)) (samplingExecCompressCached cols n R) =
          Option.bind (samplingExecCompressCached cols n R) (fun d=>some (d.1,p*d.2))
        cases samplingExecCompressCached cols n R <;> rfl

theorem sampling_gaussian_compression_prefix_charge_bound (cols : List E) (L : List (SamplingAtom E)) :
    samplingGaussianCompressionPrefixCharge cols L≤
      (Fintype.card E+2)*samplingGaussianLevelBudget (cols.length+1) (Fintype.card E+2) (Fintype.card E+2) := by
  let A := L.take (Fintype.card E+2)
  let k := Fintype.card E+2
  have hk : A.length≤k := by unfold A k; rw [List.length_take]; exact Nat.min_le_left ..
  have HB : samplingGaussianLevelBudget (cols.length+1) A.length A.length≤
      samplingGaussianLevelBudget (cols.length+1) k k := by
    unfold samplingGaussianLevelBudget
    have H₁ := Nat.mul_le_mul_left (cols.length+1) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hk) 1)
    have H₂ := Nat.mul_le_mul_left 2 hk
    omega
  exact (sampling_gaussian_circuit_charge_bound cols (fun j : Fin A.length=>(A.get j).2)).trans
    (Nat.mul_le_mul hk HB)

theorem sampling_exec_compress_cached_gaussian_charge (cols : List E) (n : ℕ)
    (L : List (SamplingAtom E)) :
    (samplingExecCompressCachedCharged cols n L).2≤n*((Fintype.card E+2)*
      samplingGaussianLevelBudget (cols.length+1) (Fintype.card E+2) (Fintype.card E+2)) := by
  let K := (Fintype.card E+2)*
    samplingGaussianLevelBudget (cols.length+1) (Fintype.card E+2) (Fintype.card E+2)
  induction n generalizing L with
  | zero => simp [samplingExecCompressCachedCharged]
  | succ n ih =>
    by_cases H : L.length≤Fintype.card E+1
    · simp [samplingExecCompressCachedCharged,H]
    · have HCharge : samplingGaussianCompressionPrefixCharge cols L≤K :=
        sampling_gaussian_compression_prefix_charge_bound cols L
      change _≤(n+1)*K
      rw [Nat.succ_mul]
      cases J : samplingExecCompressPrefixCached cols L with
      | none =>
        simp only [samplingExecCompressCachedCharged,if_neg H,J]
        exact HCharge.trans (Nat.le_add_left _ _)
      | some v =>
        rcases v with ⟨R,p⟩
        simp only [samplingExecCompressCachedCharged,if_neg H,J]
        have hi : (samplingExecCompressCachedCharged cols n R).2≤n*K := ih R
        exact (Nat.add_le_add HCharge hi).trans (Nat.add_comm K (n*K)).le

#print axioms sampling_exec_compress_cached_gaussian_charge
end FKS
