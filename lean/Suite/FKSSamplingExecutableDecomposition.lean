import Suite.FKSSamplingExecutableWalk

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5400000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- Ordered actual implementation: compute a basic vertex in the current
face by exact Gaussian elimination and boundary moves, extract its mass
at the opposite boundary, and recur only on the rank-reduced remainder. -/
def samplingExecBasicDecompose (rows : List I) (cols : List E) (A : I→E→ℚ) (b : I→ℚ) :
    ℕ → (E→ℚ) → Option (List ((E→ℚ)×ℚ))
  | 0,_ => none
  | n+1,x =>
    match samplingExecWalk rows cols A b (cols.length+1) x with
    | none => none
    | some y =>
      if cols.all (fun e=>decide (x e=y e)) then some [(y,1)]
      else
        let d (e : E) := x e-y e
        match samplingExecBoundary rows A b x d with
        | none => none
        | some (_,u) =>
          let z (e : E) := x e+u*d e
          let α := u/(1+u)
          let γ := 1/(1+u)
          (samplingExecBasicDecompose rows cols A b n z).map
            (fun L=>(y,α)::L.map (fun v=>(v.1,γ*v.2)))

theorem sampling_exec_basic_decomposition_correct (rows : List I) (cols : List E)
    (hRows : ∀ i,i∈rows) (hCols : ∀ e,e∈cols) (hnd : cols.Nodup)
    (A : I→E→ℚ) (b : I→ℚ)
    (hBounds : ∀ x∈samplingRealPolytope A b,∀ e,0≤x e∧x e≤1)
    (n : ℕ) (x : E→ℚ) (hx : ∀ i,samplingRowValue A x i≤b i)
    (hn : Fintype.card E-Module.finrank ℚ (samplingTightRowSpan A b x)<n) :
    ∃ L, samplingExecBasicDecompose rows cols A b n x=some L ∧
      samplingRationalBasicAtoms A b L ∧
      L.length≤Fintype.card E-Module.finrank ℚ (samplingTightRowSpan A b x)+1 ∧
      ∀ e,samplingRationalAtomMean L e=x e := by
  classical
  have hLen : cols.length=Fintype.card E := by
    have H : cols.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun e=>List.mem_toFinset.mpr (hCols e))
    have HH := congrArg Finset.card H
    simpa [List.toFinset_card_of_nodup hnd] using HH
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    obtain ⟨y,hWalk,hy,hY,hT⟩ := sampling_exec_walk_correct rows cols hRows hCols hnd
      A b hBounds (cols.length+1) x hx (by rw [hLen]; omega)
    by_cases hEq : x=y
    · subst y
      have hTest : cols.all (fun e=>decide (x e=x e))=true := List.all_eq_true.mpr (by simp)
      refine ⟨[(x,1)],by simp [samplingExecBasicDecompose,hWalk,hTest],
        ⟨by simpa using hy,by simp⟩,by simp,fun e=>by simp [samplingRationalAtomMean]⟩
    have hTest : cols.all (fun e=>decide (x e=y e))=false := by
      apply Bool.eq_false_iff.mpr
      intro H
      apply hEq
      funext e
      exact of_decide_eq_true (List.all_eq_true.mp H e (hCols e))
    let d := x-y
    have hD : d≠0 := fun H=>hEq (sub_eq_zero.mp H)
    have hKer (i : I) (hi : i∈samplingTightRows A b x) : samplingRowValue A d i=0 := by
      unfold samplingRowValue d
      simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (((sampling_tight_row_mem A b x i).mp hi).trans
        (((sampling_tight_row_mem A b y i).mp (hT hi)).symm))
    obtain ⟨j,u,hExec,hu,_,_,hZ,_,_,hRank⟩ := sampling_exec_boundary_correct rows hRows A b x d hx hKer
      (sampling_nonzero_direction_has_positive_slope A b hBounds x d hx hD)
    let z (e : E) := x e+u*d e
    let r (q : E→ℚ) := Fintype.card E-Module.finrank ℚ (samplingTightRowSpan A b q)
    have hR : r z<r x := by
      have hlt : Module.finrank ℚ (samplingTightRowSpan A b x) <
          Module.finrank ℚ (samplingTightRowSpan A b z) :=
        Submodule.finrank_lt_finrank_of_lt hRank
      have hle : Module.finrank ℚ (samplingTightRowSpan A b z)≤Fintype.card E := by
        simpa only [Module.finrank_fintype_fun_eq_card] using
          Submodule.finrank_le (samplingTightRowSpan A b z)
      unfold r
      omega
    obtain ⟨L,hRun,hL,hSize,hMean⟩ := ih z hZ (by change r z<n; change r x<n+1 at hn; omega)
    let α := u/(1+u)
    let γ := 1/(1+u)
    have hDen : 0<1+u := add_pos zero_lt_one hu
    have hα : 0<α := div_pos hu hDen
    have hγ : 0<γ := div_pos zero_lt_one hDen
    have hαγ : α+γ=1 := by
      unfold α γ
      rw [← add_div,add_comm u 1,div_self hDen.ne']
    refine ⟨(y,α)::L.map (fun v=>(v.1,γ*v.2)),?_,⟨?_,?_⟩,?_,?_⟩
    · have hExec' : samplingExecBoundary rows A b x (fun e=>x e-y e)=some (j,u) := hExec
      have hRun' : samplingExecBasicDecompose rows cols A b n (fun e=>x e+u*(x e-y e))=some L := hRun
      simp only [samplingExecBasicDecompose,hWalk,hTest,Bool.false_eq_true,if_false,hExec',hRun',α,γ]
      rfl
    · intro a ha
      rcases List.mem_cons.mp ha with HE|HE
      · subst a
        exact ⟨hα,hy⟩
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp HE
        exact ⟨mul_pos hγ (hL.1 v hv).1,(hL.1 v hv).2⟩
    · change α+((L.map (fun z=>(z.1,γ*z.2))).map Prod.snd).sum=1
      rw [sampling_atoms_scale_sum,hL.2,mul_one,hαγ]
    · simp only [List.length_cons,List.length_map]
      change L.length+1≤r x+1
      change L.length≤r z+1 at hSize
      omega
    · intro e
      change α*y e+samplingRationalAtomMean (L.map fun v=>(v.1,γ*v.2)) e=x e
      rw [sampling_atoms_scale_mean,hMean]
      unfold α γ z d
      simp only [Pi.sub_apply]
      field_simp [hDen.ne'] <;> ring

#print axioms sampling_exec_basic_decomposition_correct
end FKS
