import Suite.FKSSamplingExecutableDenominator
import Suite.FKSSamplingExecutableActualDecomposition
import Suite.FKSSamplingActualMassBits

namespace FKS
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4400000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- The exact ordered implementation emits at most |E|+1 basic vertices,
the correct mean, and masses on one grid with an explicit determinant
factor per extracted vertex. -/
theorem sampling_exec_fractional_decompose_with_bits (ed : E→Finset V)
    (cols : List E) (verts : List V) (hCols : ∀ e,e∈cols) (hNodup : cols.Nodup)
    (hVerts : ∀ v,v∈verts) (x : E→ℚ) (D : ℤ) (X : E→ℤ)
    (hD : 0<D) (hX : ∀ e,x e=(X e:ℚ)/(D:ℚ))
    (hne : ∀ e,(ed e).Nonempty) (hx : Feasible ed (fun e=>(x e:ℝ))) :
    ∃ (L : List ((E→ℚ)×ℚ)) (C : ℤ),
      samplingExecFractionalDecompose ed cols verts x=some L ∧
      (∀ a∈L,0<a.2 ∧ (fun e=>(a.1 e:ℝ))∈(fracSet ed).extremePoints ℝ ∧
        ∃ p : ℤ,0<p ∧ p≤D*C ∧ a.2=(p:ℚ)/((D*C:ℤ):ℚ)) ∧
      0<C ∧ C≤(samplingBasicDenominatorBound V E)^(Fintype.card E) ∧
      (L.map Prod.snd).sum=1 ∧ L.length≤Fintype.card E+1 ∧
      ∀ e,samplingRationalAtomMean L e=x e := by
  classical
  let A := samplingFractionalIntConstraint ed
  let b : E⊕V→ℤ := samplingFractionalIntRhs
  let qA : E⊕V→E→ℚ := fun i e=>A i e
  let qb : E⊕V→ℚ := fun i=>b i
  let rows : List (E⊕V) := (cols.map Sum.inl)++(verts.map Sum.inr)
  have hRows (i : E⊕V) : i∈rows := by
    cases i with
    | inl e => exact List.mem_append_left _ (List.mem_map.mpr ⟨e,hCols e,rfl⟩)
    | inr v => exact List.mem_append_right _ (List.mem_map.mpr ⟨v,hVerts v,rfl⟩)
  have hAeq : qA=samplingExecFractionalConstraint ed := sampling_fractional_int_constraint_cast ed
  have hbeq : qb=samplingExecFractionalRhs := sampling_fractional_int_rhs_cast
  have HE : samplingRealPolytope qA qb=fracSet ed := by
    rw [hAeq,hbeq]
    exact sampling_fractional_real_polytope ed
  have hBounds : ∀ y∈samplingRealPolytope qA qb,∀ e,0≤y e∧y e≤1 := by
    intro y hy e
    rw [HE] at hy
    exact ⟨hy.1 e,feasible_coordinate_le_one ed hne y hy e⟩
  have hWidth : ∀ y ∈ samplingRealPolytope qA qb, ∀ i, (qb i:ℝ)-1≤samplingRealRowValue qA y i := by
    intro y hy i
    cases i with
    | inl e =>
      have H : samplingRealRowValue qA y (Sum.inl e) = -y e := by
        unfold samplingRealRowValue qA A samplingFractionalIntConstraint
        simp only [Sum.elim_inl,apply_ite,Int.cast_neg,Int.cast_one,Int.cast_zero,
          Rat.cast_neg,Rat.cast_one,Rat.cast_zero,ite_mul,neg_one_mul,zero_mul]
        simp [Finset.sum_ite_eq']
      rw [H]
      have HY := (hBounds y hy e).2
      simp only [qb,b,samplingFractionalIntRhs,Sum.elim_inl,Int.cast_zero,Rat.cast_zero]
      linarith only [HY]
    | inr v =>
      simp only [qb,b,samplingFractionalIntRhs,Sum.elim_inr,Int.cast_one,Rat.cast_one]
      rw [sub_self]
      unfold samplingRealRowValue
      apply Finset.sum_nonneg
      intro e _
      apply mul_nonneg ?_ (hBounds y hy e).1
      simp only [qA,A,samplingFractionalIntConstraint,Sum.elim_inr]
      split <;> norm_num
  have hDen (y : E→ℚ) (hy : (fun e=>(y e:ℝ))∈(samplingRealPolytope qA qb).extremePoints ℝ) :=
    sampling_any_basic_denominator ed hne y (HE ▸ hy)
  have hXq (i : E⊕V) : samplingRowValue qA x i≤qb i := by
    have HH := (HE.symm ▸ hx : (fun e=>(x e:ℝ))∈samplingRealPolytope qA qb) i
    rw [← sampling_cast_row_value] at HH
    exact_mod_cast HH
  have hLen : cols.length=Fintype.card E := by
    have H : cols.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun e=>List.mem_toFinset.mpr (hCols e))
    have HH := congrArg Finset.card H
    simpa [List.toFinset_card_of_nodup hNodup] using HH
  obtain ⟨L,hProgram,hL,hSum,hSize,hMean⟩ :=
    sampling_exec_fractional_decompose_correct ed cols verts hCols hNodup hVerts x hne hx
  have hRun : samplingExecBasicDecompose rows cols qA qb (cols.length+1) x=some L := by
    rw [hAeq,hbeq]
    exact hProgram
  obtain ⟨C,hC,hCB,hAtoms⟩ := sampling_exec_decomposition_denominator rows cols hRows hCols hNodup
    A b _ (sampling_basic_denominator_bound_pos (V:=V) (E:=E)) hBounds hWidth hDen
    (cols.length+1) x L 1 D D X hXq (by rw [hLen]; omega) hRun (by norm_num) hD
    (by
      have H : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
      exact (div_self H).symm)
    (fun e=>by simpa using hX e)
  refine ⟨L,C,hProgram,?_,hC,hCB.trans (pow_le_pow_right₀ sampling_basic_denominator_bound_pos (Nat.sub_le ..)),
    hSum,hSize,hMean⟩
  intro a ha
  obtain ⟨hPos,hExt⟩ := hL a ha
  obtain ⟨p,hP⟩ := hAtoms a ha
  rw [one_mul] at hP
  have hBound : a.2≤1 := by
    have HH : a.2∈L.map Prod.snd := List.mem_map.mpr ⟨a,ha,rfl⟩
    have H := List.single_le_sum (fun q hq => by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
      exact (hL z hz).1.le) _ HH
    rwa [hSum] at H
  have HP : (0:ℚ)<(D*C:ℤ) := by exact_mod_cast (mul_pos hD hC)
  exact ⟨hPos,hExt,p,by exact_mod_cast (div_pos_iff_of_pos_right HP).mp (hP ▸ hPos),
    by exact_mod_cast (div_le_one HP).mp (hP ▸ hBound),hP⟩

#print axioms sampling_exec_fractional_decompose_with_bits
end FKS
