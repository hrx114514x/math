import Suite.MatroidV10SparseClosureAssembly
import Suite.MatroidV10SparsePressureReversal

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
attribute [local instance] Classical.propDecidable
variable {E Ω : Type} [Fintype E] [DecidableEq E] [Fintype Ω]

def sparseBrackets (τ : ℝ) (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ := τ*∑ o : Ω,μ o*f o

theorem sparseBrackets_add (τ : ℝ) (μ f g : Ω → ℝ) :
    sparseBrackets τ μ (fun o => f o+g o)=sparseBrackets τ μ f+sparseBrackets τ μ g := by
  simp [sparseBrackets,Finset.sum_add_distrib,mul_add]

theorem sparseBrackets_sub (τ : ℝ) (μ f g : Ω → ℝ) :
    sparseBrackets τ μ (fun o => f o-g o)=sparseBrackets τ μ f-sparseBrackets τ μ g := by
  simp [sparseBrackets,Finset.sum_sub_distrib,mul_sub]

theorem sparseBrackets_mul (τ a : ℝ) (μ f : Ω → ℝ) :
    sparseBrackets τ μ (fun o => a*f o)=a*sparseBrackets τ μ f := by
  unfold sparseBrackets
  rw [Finset.mul_sum,Finset.mul_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  ring

/-- Normalize the expected score on any fixed subset using the true
    inclusion probabilities. This is the exact operation behind (9)–(11). -/
theorem sparse_normalized_selector_score
    (τ : ℝ) (hτ : τ≠0) (x z : E → ℝ) (μ : Ω → ℝ) (S : Ω → Finset E)
    (hMarg : ∀ e,(∑ o ∈ Finset.univ.filter (fun o => e∈S o),μ o)=x e/τ) (A : Finset E) :
    sparseBrackets τ μ (fun o => rankLoad z (S o∩A)) = ∑ e ∈ A,x e*z e := by
  classical
  have hI (o : Ω) : S o∩A=A.filter (fun e => e∈S o) := by ext e; simp [and_comm]
  have hSum : (∑ o : Ω,μ o*rankLoad z (S o∩A))=∑ e ∈ A,(x e/τ)*z e := by
    simp only [hI,rankLoad,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_filter,← Finset.sum_mul,hMarg]
  unfold sparseBrackets
  rw [hSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  field_simp [hτ] <;> ring

/-- Exact_sparse (9) with actual hot labels, selection events, and remaining
    selected pivots. The deterministic characterization of selected hot
    labels and residual higher-price budget are its explicit premises. -/
theorem sparse_hot_pressure_expected_charge
    (k τ : ℝ) (hk : 0<k) (hτ : 0<τ) (hτk : τ≤k)
    (x up : E → ℝ) (hUp0 : ∀ e,0≤up e)
    (μ : Ω → ℝ) (hμ : ∀ o,0≤μ o) (hμ1 : ∑ o : Ω,μ o=1)
    (S P : Ω → Finset E) (hMarg : ∀ e,(∑ o ∈ Finset.univ.filter (fun o => e∈S o),μ o)=x e/τ)
    (R Bmass : Ω → ℝ)
    (hHot : ∀ o e, e∈S o → 3*k/5<up e → e∈P o)
    (hR : ∀ o,rankLoad up (P o)≤2*R o)
    (hB : ∀ o,Bmass o≤rankLoad x (Finset.univ.filter (fun e => 3*k/5<up e))) :
    rankLoad x (Finset.univ.filter (fun e => 3*k/5<up e))≤4*sparseBrackets τ μ R/k ∧
    sparseBrackets τ μ Bmass≤4*sparseBrackets τ μ R := by
  classical
  let J := Finset.univ.filter (fun e => 3*k/5<up e)
  have hCount := sparse_normalized_selector_score τ hτ.ne' x (fun _ => 1) μ S hMarg J
  have hScore (A : Finset E) : rankLoad (fun _ => (1:ℝ)) A=(A.card:ℝ) := by simp [rankLoad]
  simp only [hScore,mul_one] at hCount
  change sparseBrackets τ μ (fun o => ((S o∩J).card:ℝ))=rankLoad x J at hCount
  have hOne (o : Ω) : (k/2)*((S o∩J).card:ℝ)≤2*R o := by
    have hSubset : S o∩J⊆P o := by
      intro e he
      obtain ⟨hS,hJ⟩ := Finset.mem_inter.mp he
      exact hHot o e hS (Finset.mem_filter.mp hJ).2
    have hC : (∑ e ∈ S o∩J,k/2)≤rankLoad up (S o∩J) := by
      apply Finset.sum_le_sum
      intro e he
      have := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
      linarith only [this,hk]
    have hh := hC.trans ((Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun e _ _ => hUp0 e)).trans (hR o))
    simpa [nsmul_eq_mul,mul_comm] using hh
  have hNorm := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun o _ =>
      mul_le_mul_of_nonneg_left (hOne o) (hμ o))) hτ.le
  have hLeft : τ*(∑ o : Ω,μ o*(k/2*((S o∩J).card:ℝ))) =
      (k/2)*sparseBrackets τ μ (fun o => ((S o∩J).card:ℝ)) := by
    unfold sparseBrackets
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    ring
  have hRight : τ*(∑ o : Ω,μ o*(2*R o))=2*sparseBrackets τ μ R := by
    unfold sparseBrackets
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    ring
  rw [hLeft,hRight,hCount] at hNorm
  have hMass : rankLoad x J≤4*sparseBrackets τ μ R/k := by
    apply (le_div_iff₀ hk).mpr
    nlinarith only [hNorm]
  refine ⟨hMass,?_⟩
  have hB' := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun o _ =>
      mul_le_mul_of_nonneg_left (hB o) (hμ o))) hτ.le
  rw [← Finset.sum_mul,hμ1,one_mul] at hB'
  have hNorm2 := mul_le_mul_of_nonneg_right hτk (show 0≤rankLoad x J by
    rw [← hCount]
    unfold sparseBrackets
    exact mul_nonneg hτ.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (by positivity))))
  exact hB'.trans (hNorm2.trans (by
    have hh := (le_div_iff₀ hk).mp hMass
    simpa [mul_comm] using hh))

/-- Expected sparse §8 assembly, using actual selection marginals and
    counts in the partition of each selected set, not a claimed expected
    total. The pressure estimate remains explicit. -/
theorem sparse_expected_endpoint
    (k τ : ℝ) (hk : 10^10≤k) (hτ : 0<τ)
    (x : E → ℝ) (hX : 0<rankLoad x Finset.univ)
    (μ : Ω → ℝ) (hμ : ∀ o,0≤μ o) (hμ1 : ∑ o : Ω,μ o=1)
    (S P : Ω → Finset E) (gCount : Ω → ℕ)
    (hPart : ∀ o,(P o).card+gCount o=(S o).card)
    (hMarg : ∀ e,(∑ o ∈ Finset.univ.filter (fun o => e∈S o),μ o)=x e/τ)
    (R D cheap : Ω → ℝ) (hR : ∀ o,0≤R o) (hD : ∀ o,0≤D o)
    (hSample : ∀ o,rankLoad x Finset.univ≤k*((P o).card:ℝ)+(k-1)*(gCount o:ℝ)-
      (9/100)*R o-(5/1000)*D o+(5/1000+2/k)*cheap o)
    (hCheap : sparseBrackets τ μ cheap≤4*sparseBrackets τ μ R)
    (hPressure : 3*(k/1000)*(sparseBrackets τ μ (fun o => ((P o).card:ℝ))-
      sparseBrackets τ μ R/(k/1000))≤sparseBrackets τ μ (fun o => ((P o).card:ℝ))+
        1007*sparseBrackets τ μ R+1500*sparseBrackets τ μ D) :
    τ≤k-1 := by
  classical
  let X := rankLoad x Finset.univ
  let b := sparseBrackets τ μ (fun o => ((P o).card:ℝ))
  have hS := sparse_normalized_selector_score τ hτ.ne' x (fun _ => 1) μ S hMarg Finset.univ
  have hCount : sparseBrackets τ μ (fun o => ((S o).card:ℝ))=X := by
    simpa [rankLoad] using hS
  have hLocal (o : Ω) : X≤(k-1)*((S o).card:ℝ)+((P o).card:ℝ)-
      (9/100)*R o-(5/1000)*D o+(5/1000+2/k)*cheap o := by
    have hh : ((P o).card:ℝ)+(gCount o:ℝ)=((S o).card:ℝ) := by exact_mod_cast hPart o
    have hEq : k*((P o).card:ℝ)+(k-1)*(gCount o:ℝ) =
        (k-1)*((S o).card:ℝ)+((P o).card:ℝ) := by rw [← hh]; ring
    simpa only [hEq] using hSample o
  have hNorm := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun o _ =>
      mul_le_mul_of_nonneg_left (hLocal o) (hμ o))) hτ.le
  have hExpand :
      τ*(∑ o : Ω, μ o*((k-1)*((S o).card:ℝ)+((P o).card:ℝ)-
        (9/100)*R o-(5/1000)*D o+(5/1000+2/k)*cheap o)) =
      (k-1)*sparseBrackets τ μ (fun o => ((S o).card:ℝ))+b-
        (9/100)*sparseBrackets τ μ R-(5/1000)*sparseBrackets τ μ D+
          (5/1000+2/k)*sparseBrackets τ μ cheap := by
    change sparseBrackets τ μ (fun o => (k-1)*((S o).card:ℝ)+((P o).card:ℝ)-
      (9/100)*R o-(5/1000)*D o+(5/1000+2/k)*cheap o)=_
    simp only [sparseBrackets_add,sparseBrackets_sub,sparseBrackets_mul,b]
  rw [← Finset.sum_mul,hμ1,one_mul,hExpand,hCount] at hNorm
  exact sparse_global_endpoint_from_verified_charges k τ X b _ _ _ hk hX
    (mul_nonneg hτ.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (by positivity))))
    (mul_nonneg hτ.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (hR o))))
    (mul_nonneg hτ.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (hD o))))
    hNorm hCheap hPressure

#print axioms sparse_normalized_selector_score
#print axioms sparse_hot_pressure_expected_charge
#print axioms sparse_expected_endpoint
end
end MatroidBounds
