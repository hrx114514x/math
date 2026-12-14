import Suite.PrattResumeLabelCenteredBoundaryAPWeighted
import Suite.PrattResumeLabelAmplifiedLogTail
import Suite.PrattResumeLabelBoundaryCellCover
import Suite.PrattResumeLabelBoundaryModulusGeometry
import Suite.PrattResumeLabelBoundaryScaleGeometry

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3600000

def prattLabelBoundaryShells (N M : ℕ) : Finset ℕ :=
  (Finset.Ico N M).image (fun i=>i+1)

/-- Actual arithmetic boundary-diagonal aggregate, for any genuine
finite family covered by multiplier shells whose logarithmic range
has the original source-scale geometry. -/
theorem pratt_label_centered_boundary_aggregate_shells (ν : ℝ) (hν : 0<ν) :
    ∃ B T E : ℝ,10<B ∧ 1≤T ∧ 0<E ∧
      ∀ (X N M : ℕ),0<X →
      let U := Real.log (X:ℝ)
      T≤U → 1≤Real.log U → B*Real.log U≤(N:ℝ)*Real.log 2 →
      ((M-N:ℕ):ℝ)≤(2/Real.log 2+1)*Real.sqrt U →
      (∀ i∈prattLabelBoundaryShells N M, (i:ℝ)*Real.log 2≤2*Real.sqrt U) →
      ∀ (V : Finset (ℕ×ℕ)) (g : ℕ→ℝ) (c d u : ℝ),
        (∀ q,q.Prime→|g q|≤1) → |c|≤8 → 0≤d → U≤u →
        (∀ z∈V,z.1.Prime ∧ X<z.1 ∧ z.1≤2*X ∧ z.2.Prime ∧ z.2∣z.1-1) →
        (∀ z∈V,∃ i∈prattLabelBoundaryShells N M,∃ j∈prattLabelBoundaryModuli X i,
          (2:ℕ)^j<z.2 ∧ z.2≤2*2^j ∧ (2:ℕ)^i<(z.1-1)/z.2 ∧ (z.1-1)/z.2≤2*2^i) →
        (∑ z∈V,prattLabelCentered g c z.2^2)≤
          ν*(X:ℝ)*(prattLabelMomentEnvelope (prattLabelCenteredActualMoment g c) d u*(1+U)^d)+
            E*(X:ℝ)*U^(-7:ℝ) := by
  obtain ⟨B₁,A,C,hB₁,hA,hC,hCell⟩:=pratt_label_centered_AP_boundary_cell
  let L := Real.log 2
  let D := 2/L+1
  have hL : 0<L := Real.log_pos (by norm_num)
  have hD : 0<D := by unfold D; positivity
  obtain ⟨B₂,T₀,hB₂,hT₀,hT⟩:=pratt_label_amplified_boundary_numeric L D (ν/(32*A)) hL hD.le (by positivity)
  let B := max B₁ B₂
  let T := max T₀ (max 65536 (2*(10000+Real.exp 2)))
  have hB₀ : 10<B := hB₁.trans_le (le_max_left _ _)
  refine ⟨B,T,16*C*D,hB₀,hT₀.trans (le_max_left _ _),by positivity,?_⟩
  intro X N M hX
  dsimp only
  intro hU hLogU hStart hCard hUpper V g c d u hg hc hd hu hV hCover
  let U := Real.log (X:ℝ)
  let I := prattLabelBoundaryShells N M
  let J := prattLabelBoundaryModuli X
  let W := prattLabelMomentEnvelope (prattLabelCenteredActualMoment g c) d u*(1+U)^d
  have hBig : 65536≤U := (le_max_left _ _).trans ((le_max_right _ _).trans hU)
  have hExpBig : 2*(10000+Real.exp 2)≤U := (le_max_right _ _).trans ((le_max_right _ _).trans hU)
  have hU₀ : 0<U := by linarith
  have hU₁ : 1≤U := by linarith
  have hLog : 0<Real.log U := by change 1≤Real.log U at hLogU; linarith
  have hW : 0≤W := mul_nonneg (pratt_label_actual_centered_envelope g hg c d u hc hd
    (hU₀.le.trans hu)).1 (Real.rpow_nonneg (by linarith) _)
  have hB₂Start : B₂*Real.log U≤(N:ℝ)*L :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hLog.le).trans hStart
  have hB₁Start : B₁*Real.log U≤(N:ℝ)*L :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hLog.le).trans hStart
  have hILog (i : ℕ) : Real.log (((2:ℕ)^i:ℕ):ℝ)=(i:ℝ)*L := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hI (i : ℕ) (hi : i∈I) : B₁*Real.log U≤(i:ℝ)*L := by
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
    apply hB₁Start.trans
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast ((Finset.mem_Ico.mp hj).1.trans (Nat.le_succ j))) hL.le
  let F (i : ℕ) := 8*A*(X:ℝ)*W*prattLabelBoundaryKernel U ((i:ℝ)*L)+4*C*(X:ℝ)*U^(-8:ℝ)
  have hF (i : ℕ) (hi : i∈I) : 0≤F i := by
    have hV₀ : 0<(i:ℝ)*L := (mul_pos (by linarith) hLog).trans_le (hI i hi)
    unfold F prattLabelBoundaryKernel
    positivity
  have hEach (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J i) :
      prattLabelAPActualCell X (2^j) (2^i) (fun q=>prattLabelCentered g c q^2)≤F i := by
    have H := (Finset.mem_filter.mp hj).2
    obtain ⟨hQ,hll,hllLo,hllUp,hvMax,hH,hHMax,hMQ,hQX⟩:=
      pratt_label_boundary_scale_geometry X (2^j) (2^i) B₁ hX (by positivity) (by positivity)
        hB₁ H.1 H.2 hBig hExpBig hLogU
        (by rw [hILog]; exact hI i hi) (by rw [hILog]; exact hUpper i hi)
    have h := hCell X (2^j) (2^i) hQ (by positivity) (show 2≤U by linarith) hll hllLo hllUp
      (by rw [hILog]; exact hI i hi) hvMax hH hHMax hMQ hQX g c d u hg hc hd hu
    rw [hILog] at h
    exact h
  have hCoverBound := pratt_label_AP_cell_cover_sum X V I J
    (fun q=>prattLabelCentered g c q^2) (fun q=>sq_nonneg _) hV hCover
  refine hCoverBound.trans ?_
  have hS :
      (∑ i∈I,∑ j∈J i,prattLabelAPActualCell X (2^j) (2^i) (fun q=>prattLabelCentered g c q^2))
        ≤ ∑ i∈I,4*F i := by
    apply Finset.sum_le_sum
    intro i hi
    refine (Finset.sum_le_sum (fun j hj=>hEach i hi j hj)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pratt_label_boundary_moduli_card X i) (hF i hi)
  refine hS.trans ?_
  have hImg : (∑ i∈I,4*F i)=∑ i∈Finset.Ico N M,4*F (i+1) := by
    unfold I prattLabelBoundaryShells
    exact Finset.sum_image (fun _ _ _ _ h=>Nat.add_right_cancel h)
  rw [hImg]
  have hK := hT U N M ((le_max_left _ _).trans hU) hLog hB₂Start hCard
  change (∑ n∈Finset.Ico N M,prattLabelBoundaryKernel U (((n:ℝ)+1)*L))≤ν/(32*A) at hK
  have hP : Real.sqrt U*U^(-8:ℝ)≤U^(-7:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hU₀]
    exact Real.rpow_le_rpow_of_exponent_le hU₁ (by norm_num)
  have hFixed : (∑ n∈Finset.Ico N M,4*F (n+1)) =
      (32*A*(X:ℝ)*W)*(∑ n∈Finset.Ico N M,prattLabelBoundaryKernel U (((n:ℝ)+1)*L))+
        ((M-N:ℕ):ℝ)*(16*C*(X:ℝ)*U^(-8:ℝ)) := by
    have HT (n : ℕ) : 4*F (n+1)=
        (32*A*(X:ℝ)*W)*prattLabelBoundaryKernel U (((n:ℝ)+1)*L)+16*C*(X:ℝ)*U^(-8:ℝ) := by
      unfold F
      push_cast
      ring
    simp_rw [HT]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
  rw [hFixed]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hK (by positivity)).trans_eq ?_
    field_simp [hA.ne']
    <;> ring
  · calc
      _ ≤ (D*Real.sqrt U)*(16*C*(X:ℝ)*U^(-8:ℝ)) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = (16*C*D*(X:ℝ))*(Real.sqrt U*U^(-8:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)

#print axioms pratt_label_centered_boundary_aggregate_shells
end
end Pratt
