import Suite.MatroidV10SparseExpectedAccounting
import Suite.MatroidV10SparseTerminalExtensions

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E Ω : Type} [Fintype E] [Fintype Ω] [DecidableEq E]
theorem sparse_expected_quantitative_ledger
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
      sparseBrackets τ μ R/(k/1000))≤2*sparseBrackets τ μ (fun o => ((P o).card:ℝ))+
        1007*sparseBrackets τ μ R+1500*sparseBrackets τ μ D) :
    let b := sparseBrackets τ μ (fun o => ((P o).card:ℝ))
    let R' := sparseBrackets τ μ R
    let D' := sparseBrackets τ μ D
    b≤10^6/k*(R'+D') ∧ (4/1000)*(R'+D')≤(k-1-τ)*rankLoad x Finset.univ := by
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
  let R' := sparseBrackets τ μ R
  let D' := sparseBrackets τ μ D
  have hb0 : 0≤b := mul_nonneg hτ.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (by positivity)))
  have hR' : 0≤R' := mul_nonneg hτ.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (hR o)))
  have hD' : 0≤D' := mul_nonneg hτ.le (Finset.sum_nonneg (fun o _ => mul_nonneg (hμ o) (hD o)))
  have hb := sparse_no_plane_strengthened_count k b R' D' hk hb0 hR' hD' hPressure
  have hk0 : 0<k := by linarith
  have hCoef : 0≤(5/1000+2/k) := by positivity
  have he := mul_le_mul_of_nonneg_left hCheap hCoef
  have h2 : 2/k≤1/400 := (div_le_iff₀ hk0).mpr
    (by have hh : (800:ℝ)≤k := (by norm_num : (800:ℝ)≤10^10).trans hk; linarith)
  have hC := mul_le_mul_of_nonneg_right (show (4:ℝ)*(5/1000+2/k)≤3/100 by linarith only [h2]) hR'
  have hq : (10^6:ℝ)/k≤1/10000 := (div_le_iff₀ hk0).mpr (by linarith only [hk])
  have hb' := hb.trans (mul_le_mul_of_nonneg_right hq (add_nonneg hR' hD'))
  change τ*X≤(k-1)*X+b-(9/100)*R'-(5/1000)*D'+(5/1000+2/k)*sparseBrackets τ μ cheap at hNorm
  change (5/1000+2/k)*sparseBrackets τ μ cheap≤(5/1000+2/k)*(4*R') at he
  change 4*(5/1000+2/k)*R'≤(3/100)*R' at hC
  refine ⟨hb,?_⟩
  change (4/1000)*(R'+D')≤(k-1-τ)*X
  linarith only [hNorm,he,hC,hb',hR',hD']

#print axioms sparse_expected_quantitative_ledger
end
end MatroidBounds
