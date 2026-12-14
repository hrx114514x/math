import Suite.FKSSamplingRationalFaceDirection

namespace FKS
open scoped BigOperators Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4100000
attribute [local instance] Classical.propDecidable
variable {I E : Type} [DecidableEq I] [Fintype I] [DecidableEq E] [Fintype E]

def samplingRealRowValue (A : I→E→ℚ) (x : E→ℝ) (i : I) : ℝ :=
  ∑ e,(A i e:ℝ)*x e

def samplingRealPolytope (A : I→E→ℚ) (b : I→ℚ) : Set (E→ℝ) :=
  {x | ∀ i,samplingRealRowValue A x i≤b i}

theorem sampling_cast_row_value (A : I→E→ℚ) (x : E→ℚ) (i : I) :
    (samplingRowValue A x i:ℝ)=samplingRealRowValue A (fun e=>(x e:ℝ)) i := by
  simp only [samplingRowValue,samplingRealRowValue,Rat.cast_sum,Rat.cast_mul]

theorem sampling_cast_polytope (A : I→E→ℚ) (b : I→ℚ) (x : E→ℚ)
    (hx : ∀ i,samplingRowValue A x i≤b i) :
    (fun e=>(x e:ℝ))∈samplingRealPolytope A b := by
  intro i
  rw [← sampling_cast_row_value]
  exact_mod_cast hx i

theorem sampling_tight_rows_no_q_direction_extreme (A : I→E→ℚ) (b : I→ℚ) (x : E→ℚ)
    (hx : ∀ i,samplingRowValue A x i≤b i)
    (hNo : ∀ d : E→ℚ, (∀ i∈samplingTightRows A b x,samplingRowValue A d i=0)→d=0) :
    (fun e=>(x e:ℝ))∈(samplingRealPolytope A b).extremePoints ℝ := by
  classical
  let y (e : E) := (x e:ℝ)
  let W := samplingTightRows A b x
  let Q : Matrix ↥W E ℚ := fun i e=>A i.1 e
  have hNoReal (u : E→ℝ) (hU : ∀ i∈W,samplingRealRowValue A u i=0) : u=0 := by
    by_cases H : u=0
    · exact H
    · have Hq : (Q.map (Rat.castHom ℝ))*ᵥ u=0 := by
        funext i
        exact hU i.1 i.2
      obtain ⟨d,hD,hQ⟩ := sampling_rational_null_direction Q u H Hq
      exact (hD (hNo d (fun i hi=>congrFun hQ (⟨i,hi⟩ : ↥W)))).elim
  refine ⟨sampling_cast_polytope A b x hx,?_⟩
  intro p hp q hq hs
  obtain ⟨a,c,ha,hc,hac,hy⟩ := hs
  change a • p+c • q=y at hy
  have hEq (i : I) : samplingRealRowValue A y i =
      a*samplingRealRowValue A p i+c*samplingRealRowValue A q i := by
    rw [← hy]
    unfold samplingRealRowValue
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _=>by simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring)
  have hBoth (i : I) (hi : i∈W) :
      samplingRealRowValue A p i=(b i:ℝ) ∧ samplingRealRowValue A q i=(b i:ℝ) := by
    have Hi := (sampling_tight_row_mem A b x i).mp hi
    have HM : samplingRealRowValue A y i=(b i:ℝ) := by
      unfold y
      rw [← sampling_cast_row_value,Hi]
    have Hp := hp i
    have Hq := hq i
    have H1 := mul_nonneg ha.le (sub_nonneg.mpr Hp)
    have H2 := mul_nonneg hc.le (sub_nonneg.mpr Hq)
    have HE : a*((b i:ℝ)-samplingRealRowValue A p i)+c*((b i:ℝ)-samplingRealRowValue A q i)=0 := by
      calc
        _=(a+c)*(b i:ℝ)-(a*samplingRealRowValue A p i+c*samplingRealRowValue A q i) := by ring
        _=0 := by rw [← hEq,HM,hac,one_mul,sub_self]
    have hP : a*((b i:ℝ)-samplingRealRowValue A p i)=0 := by linarith only [HE,H1,H2]
    have hQ : c*((b i:ℝ)-samplingRealRowValue A q i)=0 := by linarith only [HE,H1,H2]
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hP).resolve_left ha.ne')).symm,
      (sub_eq_zero.mp ((mul_eq_zero.mp hQ).resolve_left hc.ne')).symm⟩
  have Zero (z : E→ℝ) (hz : ∀ i∈W,samplingRealRowValue A z i=(b i:ℝ)) : z=y := by
    apply sub_eq_zero.mp
    apply hNoReal
    intro i hi
    have H : samplingRealRowValue A (z-y) i=samplingRealRowValue A z i-samplingRealRowValue A y i := by
      unfold samplingRealRowValue
      simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    rw [H,hz i hi]
    have Hi := (sampling_tight_row_mem A b x i).mp hi
    unfold y
    rw [← sampling_cast_row_value,Hi,sub_self]
  exact ⟨Zero p (fun i hi=>(hBoth i hi).1),Zero q (fun i hi=>(hBoth i hi).2)⟩

theorem sampling_nonzero_direction_has_positive_slope (A : I→E→ℚ) (b : I→ℚ)
    (hBounds : ∀ x∈samplingRealPolytope A b,∀ e,0≤x e∧x e≤1)
    (x d : E→ℚ) (hx : ∀ i,samplingRowValue A x i≤b i) (hd : d≠0) :
    ∃ i,0<samplingRowValue A d i := by
  classical
  by_contra! H
  have Hp (u : ℚ) (hu : 0≤u) : (fun e=>(x e+u*d e:ℚ):E→ℝ)∈samplingRealPolytope A b := by
    apply sampling_cast_polytope
    intro i
    rw [sampling_row_value_step]
    have HE := mul_nonpos_of_nonneg_of_nonpos hu (H i)
    linarith only [HE,hx i]
  obtain ⟨e,he⟩ := Function.ne_iff.mp hd
  change d e≠0 at he
  have HX := hBounds _ (sampling_cast_polytope A b x hx) e
  have Hx0 : 0≤x e := by exact_mod_cast HX.1
  have Hx1 : x e≤1 := by exact_mod_cast HX.2
  rcases lt_or_gt_of_ne he with Hneg|Hpos
  · let u := (x e+1)/(-d e)
    have Hu : 0≤u := div_nonneg (by linarith only [Hx0]) (by linarith only [Hneg])
    have Hcalc : x e+u*d e = -1 := by
      unfold u
      field_simp [he]
      <;> ring
    have HBound := (hBounds _ (Hp u Hu) e).1
    change (0:ℝ)≤((x e+u*d e:ℚ):ℝ) at HBound
    rw [Hcalc] at HBound
    norm_num at HBound
  · let u := (2-x e)/d e
    have Hu : 0≤u := div_nonneg (by linarith only [Hx1]) Hpos.le
    have Hcalc : x e+u*d e=2 := by
      unfold u
      field_simp [he]
    have HBound := (hBounds _ (Hp u Hu) e).2
    change ((x e+u*d e:ℚ):ℝ)≤1 at HBound
    rw [Hcalc] at HBound
    norm_num at HBound

theorem sampling_rational_extreme_in_tight_face (A : I→E→ℚ) (b : I→ℚ)
    (hBounds : ∀ x∈samplingRealPolytope A b,∀ e,0≤x e∧x e≤1)
    (x : E→ℚ) (hx : ∀ i,samplingRowValue A x i≤b i) :
    ∃ y : E→ℚ,(fun e=>(y e:ℝ))∈(samplingRealPolytope A b).extremePoints ℝ ∧
      (∀ i,samplingRowValue A y i≤b i) ∧ samplingTightRows A b x⊆samplingTightRows A b y := by
  classical
  let Goal (n : ℕ) := ∀ x : E→ℚ,
    Fintype.card I-(samplingTightRows A b x).card=n →
    (∀ i,samplingRowValue A x i≤b i) →
    ∃ y : E→ℚ,(fun e=>(y e:ℝ))∈(samplingRealPolytope A b).extremePoints ℝ ∧
      (∀ i,samplingRowValue A y i≤b i) ∧ samplingTightRows A b x⊆samplingTightRows A b y
  have H (n : ℕ) : Goal n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hN hX
      by_cases H : ∀ d : E→ℚ,(∀ i∈samplingTightRows A b x,samplingRowValue A d i=0)→d=0
      · exact ⟨x,sampling_tight_rows_no_q_direction_extreme A b x hX H,hX,Finset.Subset.rfl⟩
      · push_neg at H
        obtain ⟨d,hD,hd⟩ := H
        obtain ⟨i,u,_,_,_,hF,hT,_,_⟩ := sampling_tight_face_first_boundary A b x d hX hD
          (sampling_nonzero_direction_has_positive_slope A b hBounds x d hX hd)
        let z (e : E) := x e+u*d e
        have Hlt : Fintype.card I-(samplingTightRows A b z).card<n := by
          have hV := Finset.card_lt_card hT
          have hC := Finset.card_le_univ (samplingTightRows A b z)
          change _<(samplingTightRows A b z).card at hV
          omega
        obtain ⟨y,hy,hY,hT'⟩ := ih _ Hlt z rfl hF
        exact ⟨y,hy,hY,hT.subset.trans hT'⟩
  exact H _ x rfl hx

#print axioms sampling_tight_rows_no_q_direction_extreme
#print axioms sampling_rational_extreme_in_tight_face
end
end FKS
