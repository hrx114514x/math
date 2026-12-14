import Suite.FKSSamplingExecutableWalkGrid
import Suite.FKSSamplingExecutableWalk
import Suite.FKSSamplingExecutableNullCramer
import Suite.FKSSamplingIntegralBoundary

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5800000
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

private theorem exec_tight_int_kernel_roots (rows : List I) (hRows : ∀ i,i∈rows)
    (A : I→E→ℤ) (b : I→ℤ) (x d : E→ℚ) :
    let qA : I→E→ℚ := fun i e=>A i e
    let qb : I→ℚ := fun i=>b i
    samplingRowKernel (samplingExecTight rows qA qb x) d ↔
      ∀ i∈samplingTightRows qA qb x,samplingRowValue qA d i=0 := by
  intro qA qb
  constructor
  · intro H i hi
    apply H (qA i)
    apply List.mem_map.mpr
    exact ⟨i,List.mem_filter.mpr ⟨hRows i,by
      simpa [sampling_exec_row_eq] using (sampling_tight_row_mem _ _ _ _).mp hi⟩,rfl⟩
  · intro H r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    apply H i
    apply (sampling_tight_row_mem _ _ _ _).mpr
    simpa [sampling_exec_row_eq] using (List.mem_filter.mp hi).2

private theorem exec_boundary_grid_factor_roots (A : I→E→ℤ) (b : I→ℤ)
    (hA : ∀ i e,|A i e|≤1) (x d : E→ℚ) (X a : E→ℤ)
    (D C B : ℤ) (hD : 0<D) (hC : 0<C)
    (hX : ∀ e,x e=(X e:ℚ)/(D:ℚ)) (hDcoord : ∀ e,d e=(a e:ℚ)/(C:ℚ))
    (ha : ∀ e,|a e|≤B) (j : I) (u : ℚ)
    (hSlope : 0<samplingRowValue (fun i e=>(A i e:ℚ)) d j)
    (hStep : u=((b j:ℚ)-samplingRowValue (fun i e=>(A i e:ℚ)) x j)/
      samplingRowValue (fun i e=>(A i e:ℚ)) d j) :
    ∃ (p : ℤ) (Z : E→ℤ),0<p ∧ p≤(Fintype.card E:ℤ)*B ∧
      ∀ e,x e+u*d e=(Z e:ℚ)/((D*p:ℤ):ℚ) := by
  let p := ∑ e,A j e*a e
  let k := b j*D-∑ e,A j e*X e
  have hCq : (0:ℚ)<C := by exact_mod_cast hC
  have hScale : samplingRowValue (fun i e=>(A i e:ℚ)) d j=(p:ℚ)/(C:ℚ) := by
    simp only [samplingRowValue,hDcoord,← mul_div_assoc,← Finset.sum_div,← Int.cast_mul,
      ← Int.cast_sum,p]
  have hPq : (0:ℚ)<p := (div_pos_iff_of_pos_right hCq).mp (hScale ▸ hSlope)
  have hp : 0<p := by exact_mod_cast hPq
  obtain ⟨_,hBound,hV⟩ := sampling_integral_direction_boundary A b x X a D B hD hX hA ha j hp
  refine ⟨p,fun e=>p*X e+k*a e,hp,(mul_le_mul_left hD).mp hBound,?_⟩
  intro e
  rw [← hV e]
  congr 1
  change u*d e=((b j:ℚ)-samplingRowValue (fun i e=>(A i e:ℚ)) x j)/(p:ℚ)*(a e:ℚ)
  rw [hStep,hScale,hDcoord]
  field_simp [hCq.ne',hPq.ne'] <;> ring

/-- Inputs of every preliminary null-walk frame, following the literal
Gaussian null direction and ordered boundary step. -/
def samplingExecWalkRoots (rows : List I) (cols : List E)
    (A : I→E→ℚ) (b : I→ℚ) : ℕ→(E→ℚ)→List (E→ℚ)
  | 0,_ => []
  | n+1,x =>
    x::(match samplingExecNull cols (samplingExecTight rows A b x) with
      | none => []
      | some d =>
        match samplingExecBoundary rows A b x d with
        | none => []
        | some (_,u) => samplingExecWalkRoots rows cols A b n (fun e=>x e+u*d e))

theorem sampling_exec_walk_roots_grid (rows : List I) (cols : List E)
    (hRows : ∀ i,i∈rows) (hCols : ∀ e,e∈cols) (hnd : cols.Nodup)
    (A : I→E→ℤ) (b : I→ℤ) (hA : ∀ i e,|A i e|≤1) :
    let qA : I→E→ℚ := fun i e=>A i e
    let qb : I→ℚ := fun i=>b i
    (∀ y ∈ samplingRealPolytope qA qb, ∀ e,0≤y e∧y e≤1) →
    ∀ (n : ℕ) (x : E→ℚ) (X : E→ℤ) (D : ℤ),0<D →
      (∀ e,x e=(X e:ℚ)/(D:ℚ)) → (∀ i,samplingRowValue qA x i≤qb i) →
      Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb x)<n →
      ∀ y∈samplingExecWalkRoots rows cols qA qb n x,
      (∀ i,samplingRowValue qA y i≤qb i) ∧ ∃ (C : ℤ) (Y : E→ℤ),0<C ∧
        C≤D*(samplingWalkPivotBound I E)^(Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb x)) ∧
        ∀ e,y e=(Y e:ℚ)/(C:ℚ) := by
  classical
  intro qA qb hBounds n
  let m := Fintype.card E
  let B := (m.factorial:ℤ)*((max 1 (Fintype.card I):ℕ):ℤ)^m
  let F := samplingWalkPivotBound I E
  let r (u : E→ℚ) := m-Module.finrank ℚ (samplingTightRowSpan qA qb u)
  have hF : 1≤F := le_max_left _ _
  induction n with
  | zero => intro x X D hD hX hx hf; omega
  | succ n ih =>
    intro x X D hD hX hx hf y hy
    let T := samplingTightRows qA qb x
    let K := samplingExecTight rows qA qb x
    have hEqKer (d : E→ℚ) : samplingRowKernel K d ↔
      ∀ i∈T,samplingRowValue qA d i=0 := exec_tight_int_kernel_roots rows hRows A b x d
    have hCur : ∃ (C : ℤ) (Y : E→ℤ),0<C ∧ C≤D*F^(r x) ∧
        ∀ e,x e=(Y e:ℚ)/(C:ℚ) :=
      ⟨D,X,hD,le_mul_of_one_le_right hD.le (one_le_pow₀ hF),hX⟩
    change y∈x::(match samplingExecNull cols K with
        | none => []
        | some d => match samplingExecBoundary rows qA qb x d with
          | none => []
          | some (_,u) => samplingExecWalkRoots rows cols qA qb n (fun e=>x e+u*d e)) at hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨hx,hCur⟩
    cases hN : samplingExecNull cols K with
    | none => simp [hN] at hy
    | some d =>
      obtain ⟨hDne,_,hK⟩ := (sampling_exec_null_correct cols K hnd).1 d hN
      have hDK := (hEqKer d).mp hK
      let Q (i : I) (e : E) : ℤ := if i∈T then A i e else 0
      have hQ (i : I) (e : E) : |Q i e|≤1 := by unfold Q; split <;> simp [hA]
      have hKQ (z : E→ℚ) : samplingRowKernel K z ↔ ∀ i,∑ e,(Q i e:ℚ)*z e=0 := by
        rw [hEqKer z]
        constructor
        · intro H i
          by_cases hi : i∈T
          · simpa [Q,hi,samplingRowValue,qA] using H i hi
          · simp [Q,hi]
        · intro H i hi
          change i∈T at hi
          simpa [Q,hi,samplingRowValue,qA] using H i
      obtain ⟨C,a,hC,_,ha,hCoord⟩ := sampling_exec_bounded_null_cramer cols hnd K Q hQ hKQ d hN
      obtain ⟨j,u,hExec,_,hSlope,hU,hZ,_,_,hRank⟩ :=
        sampling_exec_boundary_correct rows hRows qA qb x d hx hDK
          (sampling_nonzero_direction_has_positive_slope qA qb hBounds x d hx hDne)
      obtain ⟨p,Z,hp,hPB,hZCoord⟩ :=
        exec_boundary_grid_factor_roots A b hA x d X a D C B hD hC hX hCoord ha j u hSlope hU
      let z (e : E) := x e+u*d e
      have hRec : y∈samplingExecWalkRoots rows cols qA qb n z := by
        rw [hN] at hy
        change y∈(match samplingExecBoundary rows qA qb x d with
          | none => []
          | some (_,u) => samplingExecWalkRoots rows cols qA qb n (fun e=>x e+u*d e)) at hy
        rw [hExec] at hy
        exact hy
      have hR : r z<r x := by
        have hlt : Module.finrank ℚ (samplingTightRowSpan qA qb x) <
            Module.finrank ℚ (samplingTightRowSpan qA qb z) :=
          Submodule.finrank_lt_finrank_of_lt hRank
        have hle : Module.finrank ℚ (samplingTightRowSpan qA qb z)≤Fintype.card E := by
          simpa only [Module.finrank_fintype_fun_eq_card] using
            Submodule.finrank_le (samplingTightRowSpan qA qb z)
        unfold r m
        omega
      have hFuel : r z<n := by change r x<n+1 at hf; omega
      obtain ⟨hyFeas,M,Y,hM,hMD,hY⟩ := ih z Z (D*p) (mul_pos hD hp) hZCoord hZ hFuel y hRec
      have hPF : p≤F := hPB.trans (le_max_right _ _)
      refine ⟨hyFeas,M,Y,hM,hMD.trans ?_,hY⟩
      change (D*p)*F^(r z)≤D*F^(r x)
      calc
        _ ≤ (D*F)*F^(r z) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPF hD.le) (by positivity)
        _ = D*F^(r z+1) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF (by omega)) hD.le

#print axioms sampling_exec_walk_roots_grid
end FKS
