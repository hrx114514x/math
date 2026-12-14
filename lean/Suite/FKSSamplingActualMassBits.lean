import Suite.FKSSamplingMassDecompositionBits
import Suite.FKSSamplingActualBasicCoordinateBits
import Suite.FKSGroupGainBasicSupport
import Suite.FKSSamplingRationalBasicDecomposition

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4500000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def samplingBasicDenominatorBound (V E : Type) [Fintype V] [Fintype E] : ℤ :=
  ((Fintype.card E).factorial:ℤ)*(max 1 (Fintype.card V):ℕ)^(Fintype.card E)

theorem sampling_basic_denominator_bound_pos : 1 ≤ samplingBasicDenominatorBound V E := by
  unfold samplingBasicDenominatorBound
  have h : (1:ℤ) ≤ ((Fintype.card E).factorial:ℤ) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card E)
  have h' : (1:ℤ) ≤ ((max 1 (Fintype.card V):ℕ):ℤ) := by
    exact_mod_cast (le_max_left 1 (Fintype.card V))
  simpa using (mul_le_mul h (one_le_pow₀ (n:=Fintype.card E) h') (by norm_num) (by omega))

/-- Basic vertices with any number of zero coordinates have the same
uniform denominator bound, by applying the positive-support result. -/
theorem sampling_any_basic_denominator (ed : E → Finset V) (hne : ∀ e,(ed e).Nonempty)
    (y : E → ℚ) (hy : (fun e=>(y e:ℝ)) ∈ (fracSet ed).extremePoints ℝ) :
    ∃ (C : ℤ) (Y : E→ℤ), 0<C ∧ C≤samplingBasicDenominatorBound V E ∧
      ∀ e,y e=(Y e:ℚ)/(C:ℚ) := by
  classical
  let x (e : E) := (y e:ℝ)
  let P := {e : E // 0<x e}
  letI : Fintype P := by unfold P; infer_instance
  have HP := gain_positive_support_extreme ed x hy hne
  obtain ⟨C,Z,hC,hCB,_,hZ⟩ := gain_actual_basic_coordinate_integer_bound
    (fun e : P => ed e.val) (fun e => x e.val) HP (fun e=>e.property)
  have hCard : Fintype.card P≤Fintype.card E :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hFact : ((Fintype.card P).factorial:ℤ)≤((Fintype.card E).factorial:ℤ) := by
    exact_mod_cast Nat.factorial_le hCard
  have hPow : (Fintype.card V:ℤ)^(Fintype.card P)≤
      ((max 1 (Fintype.card V):ℕ):ℤ)^(Fintype.card E) := by
    have h1 : (Fintype.card V:ℤ)≤((max 1 (Fintype.card V):ℕ):ℤ) := by
      exact_mod_cast (le_max_right 1 (Fintype.card V))
    have h2 : (1:ℤ)≤((max 1 (Fintype.card V):ℕ):ℤ) := by
      exact_mod_cast (le_max_left 1 (Fintype.card V))
    exact (pow_le_pow_left₀ (by positivity) h1 _).trans (pow_le_pow_right₀ h2 hCard)
  let Y (e : E) : ℤ := if h : 0<x e then Z ⟨e,h⟩ else 0
  refine ⟨C,Y,hC,hCB.trans (mul_le_mul hFact hPow (by positivity) (by positivity)),?_⟩
  intro e
  by_cases H : 0<x e
  · simp only [Y,dif_pos H]
    have HH := (hZ ⟨e,H⟩).symm
    change (y e:ℝ)=(Z ⟨e,H⟩:ℝ)/(C:ℝ) at HH
    exact_mod_cast HH
  · simp only [Y,dif_neg H,Int.cast_zero,zero_div]
    have HH : x e=0 := le_antisymm (le_of_not_gt H) (hy.1.1 e)
    change (y e:ℝ)=0 at HH
    exact_mod_cast HH

def samplingFractionalIntConstraint (ed : E→Finset V) (i : E⊕V) (e : E) : ℤ :=
  i.elim (fun f=>if e=f then -1 else 0) (fun v=>if v∈ed e then 1 else 0)

def samplingFractionalIntRhs (i : E⊕V) : ℤ := i.elim (fun _=>0) (fun _=>1)

theorem sampling_fractional_int_constraint_cast (ed : E→Finset V) :
    (fun i e=>(samplingFractionalIntConstraint ed i e:ℚ))=samplingFractionalConstraint ed := by
  funext i e
  cases i <;> simp [samplingFractionalIntConstraint,samplingFractionalConstraint,apply_ite]

theorem sampling_fractional_int_rhs_cast :
    (fun i=>(samplingFractionalIntRhs i:ℚ))=@samplingFractionalRhs V E := by
  funext i
  cases i <;> simp [samplingFractionalIntRhs,samplingFractionalRhs]

/-- Actual fractional-matching decomposition with a common denominator
for every atom weight and at most one determinant factor per extraction. -/
theorem sampling_fractional_basic_decomposition_mass_bits (ed : E→Finset V)
    (hne : ∀ e,(ed e).Nonempty) (x : E→ℚ) (D : ℤ) (X : E→ℤ)
    (hD : 0<D) (hX : ∀ e,x e=(X e:ℚ)/(D:ℚ)) (hx : Feasible ed (fun e=>(x e:ℝ))) :
    ∃ (L : List ((E→ℚ)×ℚ)) (C : ℤ),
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
  have HE : samplingRealPolytope qA qb=fracSet ed := by
    unfold qA qb A b
    rw [sampling_fractional_int_constraint_cast,sampling_fractional_int_rhs_cast]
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
  obtain ⟨L,C,hL,hC,hCB,hSum,hLen,hMean⟩ :=
    sampling_mass_decomposition_denominator A b _ (sampling_basic_denominator_bound_pos (V:=V) (E:=E))
      hBounds hWidth hDen x 1 D D X hXq (by norm_num) hD (by
        have HH : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
        rw [div_self HH]) (fun e => by simpa using hX e)
  refine ⟨L,C,?_,hC,hCB.trans (pow_le_pow_right₀ sampling_basic_denominator_bound_pos (Nat.sub_le ..)),
    hSum,hLen.trans (Nat.add_le_add_right (Nat.sub_le ..) 1),fun e=>by simpa using hMean e⟩
  intro a ha
  obtain ⟨hp,hb,p,hQ⟩ := hL a ha
  have hBound : a.2≤1 := by
    have HH : a.2∈L.map Prod.snd := List.mem_map.mpr ⟨a,ha,rfl⟩
    have H := List.single_le_sum (fun q hq => by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
      exact (hL z hz).1.le) _ HH
    rwa [hSum] at H
  have HPos : (0:ℚ)<(D*C:ℤ) := by exact_mod_cast (mul_pos hD hC)
  refine ⟨hp,HE ▸ hb,p,?_,?_,hQ⟩
  · have HH := (div_pos_iff_of_pos_right HPos).mp (hQ ▸ hp)
    exact_mod_cast HH
  · have HH := (div_le_one HPos).mp (hQ ▸ hBound)
    exact_mod_cast HH

#print axioms sampling_fractional_basic_decomposition_mass_bits
end
end FKS
