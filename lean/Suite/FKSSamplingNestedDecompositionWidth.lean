import Suite.FKSSamplingDecompositionRootsGrid
import Suite.FKSSamplingWalkRootsGrid
import Suite.FKSSamplingGaussianForwardBits
namespace FKS
set_option linter.unusedSectionVars false
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

theorem sampling_box_of_unit_grid (C W B : ℤ) (z : ℚ) (hC : 0<C) (hB : C≤B)
    (hz : z=(W:ℚ)/(C:ℚ)) (h0 : 0≤z) (h1 : z≤1) : samplingRationalBitsBox B z := by
  have hc : (0:ℚ)<(C:ℚ) := by exact_mod_cast hC
  have hW0 : 0≤W := by
    have H := (le_div_iff₀ hc).mp (hz ▸ h0)
    rw [zero_mul] at H
    exact_mod_cast H
  have hW1 : W≤C := by
    have H := (div_le_one hc).mp (hz ▸ h1)
    exact_mod_cast H
  rw [hz]
  exact sampling_rat_box_of_ratio W C B hC.ne' (by simpa [abs_of_nonneg hW0] using hW1.trans hB)
    (by simpa [abs_of_pos hC] using hB)

/-- Normalizing a bounded residual state does not incur another factor:
both residual mass and the unnormalized vector share C, so
the actual coordinate has denominator T and |W| ≤ T ≤ C. -/
theorem sampling_residual_state_width (x : E→ℚ) (t : ℚ)
    (C T B : ℤ) (W : E→ℤ) (hC : 0<C) (hB : C≤B) (ht : 0<t) (ht1 : t≤1)
    (hx : ∀ e,0≤x e∧x e≤1) (hT : t=(T:ℚ)/(C:ℚ))
    (hW : ∀ e,t*x e=(W e:ℚ)/(C:ℚ)) :
    samplingRationalBitsBox B t ∧
      (∀ e,samplingRationalBitsBox B (x e)) ∧
      ∀ e,samplingRationalBitsBox B (t*x e) := by
  have hCq : (0:ℚ)<(C:ℚ) := by exact_mod_cast hC
  have hTp : 0<T := by
    have H := (div_pos_iff_of_pos_right hCq).mp (hT ▸ ht)
    exact_mod_cast H
  have hTC : T≤C := by
    have H := (div_le_one hCq).mp (hT ▸ ht1)
    exact_mod_cast H
  have hTq : (T:ℚ)≠0 := by exact_mod_cast hTp.ne'
  have hNorm (e : E) : x e=(W e:ℚ)/(T:ℚ) := by
    have H := hW e
    rw [hT] at H
    apply (eq_div_iff hTq).mpr
    field_simp [hCq.ne'] at H
    linarith
  refine ⟨sampling_box_of_unit_grid C T B t hC hB hT ht.le ht1,?_,?_⟩
  · intro e
    exact sampling_box_of_unit_grid T (W e) B (x e) hTp (hTC.trans hB) (hNorm e) (hx e).1 (hx e).2
  · intro e
    exact sampling_box_of_unit_grid C (W e) B (t*x e) hC hB (hW e)
      (mul_nonneg ht.le (hx e).1) ((mul_le_mul_of_nonneg_left (hx e).2 ht.le).trans (by simpa using ht1))

#print axioms sampling_residual_state_width
theorem sampling_exec_decomposition_roots_feasible (rows : List I) (cols : List E)
    (hRows : ∀ i,i∈rows) (hCols : ∀ e,e∈cols) (hnd : cols.Nodup)
    (A : I→E→ℚ) (b : I→ℚ)
    (hBounds : ∀ y∈samplingRealPolytope A b,∀ e,0≤y e∧y e≤1) :
    ∀ (n : ℕ) (x : E→ℚ) (t : ℚ), (∀ i,samplingRowValue A x i≤b i) →
      ∀ a∈samplingExecDecompositionRoots rows cols A b n x t,
        ∀ i,samplingRowValue A a.1 i≤b i := by
  classical
  have hLen : cols.length=Fintype.card E := by
    have H : cols.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun e=>List.mem_toFinset.mpr (hCols e))
    have HH := congrArg Finset.card H
    simpa [List.toFinset_card_of_nodup hnd] using HH
  intro n
  induction n with
  | zero => simp [samplingExecDecompositionRoots]
  | succ n ih =>
    intro x t hx a ha
    obtain ⟨y,hWalk,_,_,hSub⟩ := sampling_exec_walk_correct rows cols hRows hCols hnd
      A b hBounds (cols.length+1) x hx (by rw [hLen]; omega)
    by_cases hSame : x=y
    · subst y
      simp [samplingExecDecompositionRoots,hWalk] at ha
      subst a
      exact hx
    have hTest : cols.all (fun e=>decide (x e=y e))=false := by
      apply Bool.eq_false_iff.mpr
      intro H
      apply hSame
      funext e
      exact of_decide_eq_true (List.all_eq_true.mp H e (hCols e))
    let d (e : E) := x e-y e
    have hDne : d≠0 := by
      intro h
      apply hSame
      funext e
      exact sub_eq_zero.mp (congrFun h e)
    have hEval (i : I) : samplingRowValue A d i=samplingRowValue A x i-samplingRowValue A y i := by
      unfold samplingRowValue d
      simp only [mul_sub,Finset.sum_sub_distrib]
    have hKer (i : I) (hi : i∈samplingTightRows A b x) : samplingRowValue A d i=0 := by
      rw [hEval,(sampling_tight_row_mem _ _ _ _).mp hi,
        (sampling_tight_row_mem _ _ _ _).mp (hSub hi),sub_self]
    obtain ⟨j,u,hExec,_,_,_,hZ,_,_,_⟩ :=
      sampling_exec_boundary_correct rows hRows A b x d hx hKer
        (sampling_nonzero_direction_has_positive_slope A b hBounds x d hx hDne)
    have hExec' : samplingExecBoundary rows A b x (fun e=>x e-y e)=some (j,u) := hExec
    simp only [samplingExecDecompositionRoots,hWalk,hTest,Bool.false_eq_true,if_false,hExec',
      List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact hx
    · exact ih _ _ hZ _ ha

/-- One bound for every normalized outer root and every inner null-walk
root nested under it. The two determinant factor products multiply,
rather than compounding the bit estimate under every arithmetic step. -/
theorem sampling_exec_nested_decomposition_walk_width (rows : List I) (cols : List E)
    (hRows : ∀ i,i∈rows) (hCols : ∀ e,e∈cols) (hnd : cols.Nodup)
    (A : I→E→ℤ) (b : I→ℤ) (B : ℤ) (hB : 1≤B) (hA : ∀ i e,|A i e|≤1) :
    let qA : I→E→ℚ := fun i e=>A i e
    let qb : I→ℚ := fun i=>b i
    (∀ y ∈ samplingRealPolytope qA qb, ∀ e, 0 ≤ y e ∧ y e ≤ 1) →
    (∀ y ∈ samplingRealPolytope qA qb, ∀ i, (qb i:ℝ)-1≤samplingRealRowValue qA y i) →
    (∀ y : E→ℚ, (fun e=>(y e:ℝ))∈(samplingRealPolytope qA qb).extremePoints ℝ →
       ∃ (C : ℤ) (Y : E→ℤ), 0<C ∧ C≤B ∧ ∀ e,y e=(Y e:ℚ)/(C:ℚ)) →
    ∀ (x : E→ℚ) (D : ℤ) (X : E→ℤ), 0<D →
      (∀ e,x e=(X e:ℚ)/(D:ℚ)) → (∀ i,samplingRowValue qA x i≤qb i) →
      let m := Fintype.card E
      let P := D*B^m
      let Q := P*(samplingWalkPivotBound I E)^m
      ∀ a∈samplingExecDecompositionRoots rows cols qA qb (m+1) x 1,
        samplingRationalBitsBox P a.2 ∧
        (∀ e,samplingRationalBitsBox P (a.1 e) ∧ samplingRationalBitsBox P (a.2*a.1 e)) ∧
        ∀ y∈samplingExecWalkRoots rows cols qA qb (m+1) a.1,
          ∀ e,samplingRationalBitsBox Q (y e) := by
  intro qA qb hBounds hWidth hDen x D X hD hX hx m P Q a ha
  have hdQ : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
  obtain ⟨ht,ht1,haUnit,C,T,W,hC,hCap,htEq,hW⟩ :=
    sampling_exec_decomposition_roots_grid rows cols hRows hCols hnd A b B hB hBounds hWidth hDen
      (m+1) x 1 D D X hx (by omega) (by norm_num) (by norm_num) hD
      (div_self hdQ).symm (fun e=>by simpa using hX e) a ha
  have hCP : C≤P :=
    hCap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.sub_le ..)) hD.le)
  have hState := sampling_residual_state_width a.1 a.2 C T P W hC hCP ht ht1 haUnit htEq hW
  refine ⟨hState.1,fun e=>⟨hState.2.1 e,hState.2.2 e⟩,?_⟩
  have hCq : (0:ℚ)<(C:ℚ) := by exact_mod_cast hC
  have hTp : 0<T := by
    have H := (div_pos_iff_of_pos_right hCq).mp (htEq ▸ ht)
    exact_mod_cast H
  have hTC : T≤C := by
    have H := (div_le_one hCq).mp (htEq ▸ ht1)
    exact_mod_cast H
  have hTq : (T:ℚ)≠0 := by exact_mod_cast hTp.ne'
  have hNorm (e : E) : a.1 e=(W e:ℚ)/(T:ℚ) := by
    have H := hW e
    rw [htEq] at H
    apply (eq_div_iff hTq).mpr
    field_simp [hCq.ne'] at H
    linarith
  -- The inner walk requires feasibility, not merely coordinate bounds.
  have hPublic : ∀ i,samplingRowValue qA a.1 i≤qb i := by
    exact sampling_exec_decomposition_roots_feasible rows cols hRows hCols hnd qA qb hBounds
      (m+1) x 1 hx a ha
  intro y hy e
  obtain ⟨hyFeas,C',Y,hC',hCap',hYE⟩ :=
    sampling_exec_walk_roots_grid rows cols hRows hCols hnd A b hA hBounds (m+1) a.1 W T
      hTp hNorm hPublic (by omega) y hy
  have hRange : (fun e=>(y e:ℝ))∈samplingRealPolytope qA qb := by
    intro i
    have H : (samplingRowValue qA y i:ℝ)≤(qb i:ℝ) := by exact_mod_cast hyFeas i
    rwa [sampling_cast_row_value] at H
  obtain ⟨hle,hge⟩ := hBounds _ hRange e
  refine sampling_box_of_unit_grid C' (Y e) Q (y e) hC' (hCap'.trans ?_) (hYE e)
    (by exact_mod_cast hle) (by exact_mod_cast hge)
  have hF : 1≤samplingWalkPivotBound I E := le_max_left _ _
  exact mul_le_mul (hTC.trans hCP) (pow_le_pow_right₀ hF (Nat.sub_le ..)) (by positivity)
    (hTp.le.trans (hTC.trans hCP))

#print axioms sampling_exec_nested_decomposition_walk_width
end FKS
