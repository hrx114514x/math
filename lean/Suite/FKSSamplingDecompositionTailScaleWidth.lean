import Suite.FKSSamplingNestedDecompositionWidth
import Suite.FKSSamplingGaussianCachedDecomposition

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

/-- Bounding every literal recursively scaled output mass. Use the
child's current coordinate grid and its own face dimension; a tail
mass is bounded before multiplication by the parent coefficient. -/
theorem sampling_decomposition_tail_scale_width (rows : List I) (cols : List E)
    (hRows : ∀ i,i∈rows) (hCols : ∀ e,e∈cols) (hnd : cols.Nodup)
    (A : I→E→ℤ) (b : I→ℤ) (B : ℤ) (hB : 1≤B) :
    let qA : I→E→ℚ := fun i e=>A i e
    let qb : I→ℚ := fun i=>b i
    (∀ y ∈ samplingRealPolytope qA qb, ∀ e, 0 ≤ y e ∧ y e ≤ 1) →
    (∀ y ∈ samplingRealPolytope qA qb, ∀ i, (qb i:ℝ)-1≤samplingRealRowValue qA y i) →
    (∀ y : E→ℚ, (fun e=>(y e:ℝ))∈(samplingRealPolytope qA qb).extremePoints ℝ →
       ∃ (C : ℤ) (Y : E→ℤ), 0<C ∧ C≤B ∧ ∀ e,y e=(Y e:ℚ)/(C:ℚ)) →
    ∀ (n : ℕ) (x : E→ℚ) (L : List ((E→ℚ)×ℚ)) (D : ℤ) (X : E→ℤ),
      0<D → (∀ e,x e=(X e:ℚ)/(D:ℚ)) → (∀ i,samplingRowValue qA x i≤qb i) →
      Fintype.card E-Module.finrank ℚ (samplingTightRowSpan qA qb x)<n →
      samplingExecBasicDecomposeCached rows cols qA qb n x=some L →
      ∀ (c : ℚ) (S : ℤ),samplingRationalBitsBox S c →
        let P := D*B^(Fintype.card E)
        (∀ a∈L,samplingRationalBitsBox P a.2 ∧ samplingRationalBitsBox (S*P) (c*a.2)) := by
  intro qA qb hBounds hWidth hDen n x L D X hD hX hx hFuel hCached c S hS P
  have hRun := (sampling_exec_basic_decompose_cached_eq rows cols hCols qA qb n x).symm.trans hCached
  have hDq : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
  obtain ⟨C,hC,hCB,hMass⟩ := sampling_exec_decomposition_denominator rows cols hRows hCols hnd
    A b B hB hBounds hWidth hDen n x L 1 D D X hx hFuel hRun (by norm_num) hD
      (div_self hDq).symm (fun e=>by simpa using hX e)
  obtain ⟨L',hL',hAtoms,_,_⟩ := sampling_exec_basic_decomposition_correct rows cols hRows hCols hnd
    qA qb hBounds n x hx hFuel
  have hEQ : L'=L := Option.some.inj (hL'.symm.trans hRun)
  subst L'
  intro a ha
  have hOne : a.2≤1 := by
    have H := List.single_le_sum (fun b hb=>by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
      exact (hAtoms.1 z hz).1.le) _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
    rwa [hAtoms.2] at H
  obtain ⟨k,hk⟩ := hMass a ha
  have hK : a.2=(k:ℚ)/((D*C:ℤ):ℚ) := by simpa only [one_mul] using hk
  have hP : D*C≤P := mul_le_mul_of_nonneg_left
    (hCB.trans (pow_le_pow_right₀ hB (Nat.sub_le ..))) hD.le
  have hB1 : samplingRationalBitsBox P a.2 :=
    sampling_box_of_unit_grid (D*C) k P a.2 (mul_pos hD hC) hP hK (hAtoms.1 a ha).1.le hOne
  exact ⟨hB1,sampling_rat_box_mul _ _ _ _ hS hB1⟩

#print axioms sampling_decomposition_tail_scale_width
end FKS
