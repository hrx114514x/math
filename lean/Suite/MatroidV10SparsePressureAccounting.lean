import Suite.MatroidV10SparseExpectedAccounting

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E Ω : Type} [Fintype E] [DecidableEq E] [Fintype Ω]

theorem sparseBrackets_mono (τ : ℝ) (hτ : 0≤τ) (μ : Ω → ℝ) (hμ : ∀ o,0≤μ o)
    (f g : Ω → ℝ) (h : ∀ o,f o≤g o) : sparseBrackets τ μ f≤sparseBrackets τ μ g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (h o) (hμ o))) hτ

theorem sparseBrackets_const (τ a : ℝ) (μ : Ω → ℝ) (hμ1 : ∑ o : Ω,μ o=1) :
    sparseBrackets τ μ (fun _ => a)=τ*a := by
  unfold sparseBrackets
  rw [← Finset.sum_mul,hμ1,one_mul]

/-- Actual selected-set marginal and residual pivots imply the lower
    mass of the pressure set K used at the beginning of Eq. (10). -/
theorem sparse_pressure_set_mass_lower
    (τ h : ℝ) (hτ : 0<τ) (hh : 0<h)
    (x : E → ℝ) (K : Finset E)
    (μ : Ω → ℝ) (hμ : ∀ o,0≤μ o)
    (S P : Ω → Finset E) (hP : ∀ o,P o⊆S o)
    (hMarg : ∀ e,(∑ o ∈ Finset.univ.filter (fun o => e∈S o),μ o)=x e/τ)
    (R₀ : Ω → ℝ) (hFew : ∀ o,((P o\K).card:ℝ)≤R₀ o/h) :
    sparseBrackets τ μ (fun o => ((P o).card:ℝ))-sparseBrackets τ μ R₀/h≤rankLoad x K := by
  classical
  have hWeight := sparse_normalized_selector_score τ hτ.ne' x (fun _ => 1) μ S hMarg K
  have hScore : sparseBrackets τ μ (fun o => ((S o∩K).card:ℝ))=rankLoad x K := by
    simp only [rankLoad,Finset.sum_const,nsmul_eq_mul,mul_one] at *
    exact hWeight
  have hCard (o : Ω) : ((P o).card:ℝ)-R₀ o/h≤((S o∩K).card:ℝ) := by
    have hsub : P o∩K⊆S o∩K := Finset.inter_subset_inter (hP o) (Finset.Subset.refl _)
    have hle : ((P o∩K).card:ℝ)≤((S o∩K).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hu : (P o\K) ∪ (P o∩K)=P o := by ext e; by_cases h : e∈K <;> simp [h]
    have hd : Disjoint (P o\K) (P o∩K) := Finset.disjoint_left.mpr (fun e he hf =>
      (Finset.mem_sdiff.mp he).2 ((Finset.mem_inter.mp hf).2))
    have hsum : ((P o\K).card:ℝ)+((P o∩K).card:ℝ)=((P o).card:ℝ) := by
      have hh := Finset.card_union_of_disjoint hd
      rw [hu] at hh
      exact_mod_cast hh.symm
    linarith only [hFew o,hle,hsum]
  have hBr := sparseBrackets_mono τ hτ.le μ hμ _ _ hCard
  rw [sparseBrackets_sub,hScore] at hBr
  have heq : sparseBrackets τ μ (fun o => R₀ o/h)=sparseBrackets τ μ R₀/h := by
    have hFun : (fun o => R₀ o/h)=(fun o => (1/h)*R₀ o) := by funext o; ring
    rw [hFun,sparseBrackets_mul]
    ring
  rwa [heq] at hBr

/-- Exact sparse (11) from actual set masses. The delta form also serves
    the no-plane proof, where k−τ≤2 rather than k−τ≤1. -/
theorem sparse_pressure_equation_eleven
    (k τ δ : ℝ) (hk : 0<k) (hτ : 0<τ) (hτk : τ≤k) (hDelta : k-τ≤δ)
    (x : E → ℝ) (hx : ∀ e,0≤x e) (K : Finset E)
    (μ : Ω → ℝ) (hμ : ∀ o,0≤μ o) (hμ1 : ∑ o : Ω,μ o=1)
    (P U : Ω → Finset E) (R D : ℝ) (hR : 0≤R)
    (hMass : sparseBrackets τ μ (fun o => ((P o).card:ℝ))-R/(k/1000)≤rankLoad x K)
    (hOutside : sparseBrackets τ μ (fun o => rankLoad x (K\U o))≤1000*D+4*R)
    (hClosure : ∀ o,rankLoad x (U o)≤k*((P o).card:ℝ)) :
    sparseBrackets τ μ (fun o => rankLoad x (U o\K))≤
      δ*sparseBrackets τ μ (fun o => ((P o).card:ℝ))+1004*R+1000*D := by
  classical
  let b := sparseBrackets τ μ (fun o => ((P o).card:ℝ))
  have hSplit (A B : Finset E) :
      rankLoad x (A\B)=rankLoad x A-rankLoad x B+rankLoad x (B\A) := by
    have hSum (S T : Finset E) :
        rankLoad x (S\T)+rankLoad x (S∩T)=rankLoad x S := by
      have hu : (S\T)∪(S∩T)=S := by ext e; by_cases h : e∈T <;> simp [h]
      have hd : Disjoint (S\T) (S∩T) := Finset.disjoint_left.mpr (fun e he hf =>
        (Finset.mem_sdiff.mp he).2 (Finset.mem_inter.mp hf).2)
      exact (Finset.sum_union hd).symm.trans (congrArg (rankLoad x) hu)
    have h1 := hSum A B
    have h2 := hSum B A
    rw [Finset.inter_comm B A] at h2
    linarith only [h1,h2]
  have hEq : sparseBrackets τ μ (fun o => rankLoad x (U o\K))=
      sparseBrackets τ μ (fun o => rankLoad x (U o))-τ*rankLoad x K+
        sparseBrackets τ μ (fun o => rankLoad x (K\U o)) := by
    simp_rw [hSplit _ K]
    rw [sparseBrackets_add,sparseBrackets_sub,sparseBrackets_const τ _ μ hμ1]
  have hU := sparseBrackets_mono τ hτ.le μ hμ _ _ hClosure
  rw [sparseBrackets_mul] at hU
  have hK := mul_le_mul_of_nonneg_left hMass hτ.le
  have hRBound : τ*(R/(k/1000))≤1000*R := by
    have h0 : 0≤R/(k/1000) := by positivity
    have h := mul_le_mul_of_nonneg_right hτk h0
    have hh : k*(R/(k/1000))=1000*R := by field_simp [hk.ne']; ring
    rwa [hh] at h
  have hb : 0≤b := mul_nonneg hτ.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (by positivity)))
  have hB := mul_le_mul_of_nonneg_right hDelta hb
  rw [hEq]
  change _≤δ*b+1004*R+1000*D
  change τ*(b-R/(k/1000))≤_ at hK
  change _≤k*b at hU
  nlinarith only [hU,hK,hRBound,hB,hOutside]

#print axioms sparse_pressure_set_mass_lower
#print axioms sparse_pressure_equation_eleven
end
end MatroidBounds
