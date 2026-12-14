import Suite.MatroidV22RainbowAnchorChoice
import Suite.MatroidV10SparsePressureAccounting

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C Ω : Type} [Fintype E] [Fintype C] [Fintype Ω]
  [DecidableEq E] [DecidableEq C]

/-- Exact small-pivot estimate in equations (2)--(3) of the early
sparse and rainbow manuscripts. The high-coordinate exceptional part
is paid for directly by the original quadratic variance. -/
theorem sparse_rainbow_small_pivot_ledger
    (k H τ : ℝ) (hk : 0<k) (hH : 2≤H) (hHk : H≤k/100) (hτ : 0<τ)
    (x : E→ℝ) (hx : ∀ a,0≤x a ∧ x a≤1)
    (μ : Ω→ℝ) (hμ : ∀ o,0≤μ o)
    (S : Ω→Finset E) (hMarg : ∀ a,(∑ o∈Finset.univ.filter (fun o => a∈S o),μ o)=x a/τ)
    (A : Ω→E→Finset E) (anchor : Ω→E→C) (ord : E→C→Prop) (w : Ω→E→ℝ)
    (hOrd : ∀ f, k-H≤(((Finset.univ : Finset C).filter (ord f)).card:ℝ))
    (hAnchor : ∀ o f, f∈S o → ∀ a∈A o f,ord f (anchor o a))
    (hCap : ∀ o f,f∈S o → ∀ c,ord f c →
      x f+rankLoad (w o) ((A o f).filter (fun a => anchor o a=c))≤1) :
    let P (o : Ω) := (S o).filter (fun f => rankLoad (w o) (A o f)<k-4*H)
    let D (o : Ω) := ∑ f∈S o,∑ c∈Finset.univ.filter (ord f),
      (1-x f-rankLoad (w o) ((A o f).filter (fun a => anchor o a=c)))
    let V := ∑ e : E,(k*x e-1)^2
    sparseBrackets τ μ (fun o => ((P o).card:ℝ))≤
      sparseBrackets τ μ D/(2*H)+4*V/(k*H) := by
  classical
  dsimp only
  let P (o : Ω) := (S o).filter (fun f => rankLoad (w o) (A o f)<k-4*H)
  let F (o : Ω) (f : E) (c : C) := (A o f).filter (fun a => anchor o a=c)
  let O (f : E) := (Finset.univ : Finset C).filter (ord f)
  let δ (o : Ω) (f : E) := ∑ c∈O f,(1-x f-rankLoad (w o) (F o f c))
  let D (o : Ω) := ∑ f∈S o,δ o f
  let V := ∑ e : E,(k*x e-1)^2
  let Low (o : Ω) := (P o).filter (fun a => k*x a≤H)
  let High := (Finset.univ : Finset E).filter (fun a => H<k*x a)
  have hδ (o : Ω) (f : E) (hf : f∈S o) : 0≤δ o f := by
    apply Finset.sum_nonneg
    intro c hc
    have h := hCap o f hf c (Finset.mem_filter.mp hc).2
    change x f+rankLoad (w o) (F o f c)≤1 at h
    linarith
  have hBudget (o : Ω) (f : E) (hf : f∈Low o) : 2*H≤δ o f := by
    obtain ⟨hf,hL⟩ := Finset.mem_filter.mp hf
    obtain ⟨hf,hP⟩ := Finset.mem_filter.mp hf
    have hMass : (∑ c∈O f,rankLoad (w o) (F o f c))=rankLoad (w o) (A o f) := by
      rw [← sparse_direct_volume_partition (anchor o) (w o) (A o f)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hno
      have hE : F o f c=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro a ha
        obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
        exact hno (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hAnchor o f hf a ha⟩)
      simp [hE,rankLoad]
    unfold δ
    rw [Finset.sum_sub_distrib,hMass,Finset.sum_const,nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_right (hOrd f) (sub_nonneg.mpr (hx f).2)
    have hh : 0≤H*x f := mul_nonneg (by linarith) (hx f).1
    change k*x f≤H at hL
    change rankLoad (w o) (A o f)<k-4*H at hP
    nlinarith only [h,hh,hL,hP]
  have hLow (o : Ω) : ((Low o).card:ℝ)≤D o/(2*H) := by
    apply (le_div_iff₀ (show 0<2*H by linarith)).mpr
    calc
      ((Low o).card:ℝ)*(2*H) = ∑ _a∈Low o,2*H := by simp [nsmul_eq_mul]
      _ ≤ D o := ?_
    apply (Finset.sum_le_sum (hBudget o)).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (fun f hf _ => hδ o f hf)
  have hSplit (o : Ω) : ((P o).card:ℝ)≤((Low o).card:ℝ)+((S o∩High).card:ℝ) := by
    have ht : P o⊆Low o∪(S o∩High) := by
      intro a ha
      by_cases h : k*x a≤H
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp ha).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h⟩⟩)
    exact_mod_cast (Finset.card_le_card ht).trans (Finset.card_union_le _ _)
  have hHigh : rankLoad x High≤4*V/(k*H) := by
    have hKH : 0<k*H := mul_pos hk (by linarith)
    apply (le_div_iff₀ hKH).mpr
    rw [mul_comm,rankLoad,Finset.mul_sum]
    calc
      _ ≤ ∑ e∈High,4*(k*x e-1)^2 := Finset.sum_le_sum (fun e he => by
        have hh := (Finset.mem_filter.mp he).2
        have h2 : 2≤k*x e := hH.trans hh.le
        have hp := mul_nonneg (show 0≤k*x e by linarith) (show 0≤k*x e-H by linarith)
        have hs := mul_nonneg (show 0≤k*x e-2 by linarith) (show 0≤3*(k*x e)-2 by linarith)
        nlinarith only [hp,hs])
      _ ≤ ∑ e : E,4*(k*x e-1)^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => by positivity)
      _ = 4*V := by rw [Finset.mul_sum]
  have hD : sparseBrackets τ μ (fun o => ((Low o).card:ℝ))≤sparseBrackets τ μ D/(2*H) := by
    have h := sparseBrackets_mono τ hτ.le μ hμ _ _ hLow
    have hr : (fun o => D o/(2*H))=fun o => (2*H)⁻¹*D o := by funext o; rw [div_eq_inv_mul]
    rw [hr,sparseBrackets_mul,← div_eq_inv_mul] at h
    exact h
  have hF : sparseBrackets τ μ (fun o => ((S o∩High).card:ℝ))=rankLoad x High := by
    have h := sparse_normalized_selector_score τ hτ.ne' x (fun _ => 1) μ S hMarg High
    simpa [rankLoad,Finset.sum_const] using h
  have h := sparseBrackets_mono τ hτ.le μ hμ _ _ hSplit
  rw [sparseBrackets_add,hF] at h
  exact h.trans (add_le_add hD hHigh)

#print axioms sparse_rainbow_small_pivot_ledger
end
end MatroidBounds
