import Suite.FKSSamplingDirtyComponents
import Suite.FKSRetainBudgetGlobal

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sample_mean_add (p : Finset E→ℝ) (F G : Finset E→Finset E→ℝ) :
    independentMean p (fun s t => F s t+G s t)=independentMean p F+independentMean p G := by
  simp only [independentMean,mul_add,Finset.sum_add_distrib]

theorem sample_mean_scale (p : Finset E→ℝ) (a : ℝ) (F : Finset E→Finset E→ℝ) :
    independentMean p (fun s t => a*F s t)=a*independentMean p F := by
  simp only [independentMean,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem sample_mean_left (p : Finset E→ℝ) (hp : (∑ s,p s)=1) (F : Finset E→ℝ) :
    independentMean p (fun s _ => F s)=∑ s,p s*F s := by
  unfold independentMean
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [mul_right_comm (p s) _ (F s),← Finset.mul_sum,hp,mul_one]

def highLowLoss (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (p : Finset E→ℝ) : ℝ :=
  independentMean p (fun s t => ∑ e∈priceHigh h τ s,lowInterference ed h τ t e/τ)

theorem highLowLoss_is_marginal_sum (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (p : Finset E→ℝ) :
    highLowLoss ed h τ p =
      ∑ e,∑ f,marginal p e*marginal p f*high_low_price_kernel ed h τ e f :=
  high_low_loss_exact ed h τ p

/-- Original dirty-component inequality (D0): averages exact physical
    high-cut components and actual independent projected loss. -/
theorem dirty_components_mean (ed : E→Finset V) (h : E→ℝ) (τ σ ρ : ℝ)
    (Bad : Finset E→Prop) [DecidablePred Bad] (p : Finset E→ℝ) (hp : Law ed p)
    (n : ℕ) (hcard : ∀ s,0<p s → s.card≤n)
    (hh : ∀ e,0≤h e) (hτ : 0<τ) (hσ : 0<σ)
    (hBad : (∑ s,if Bad s then p s else 0)≤ρ) :
    independentMean p (fun s t => ((actualDirtyComponents ed h τ σ Bad s t).card:ℝ))
      ≤ 2*highLowLoss ed h τ p/σ+4*(n:ℝ)*ρ := by
  classical
  let L (s t : Finset E) := ∑ e∈priceHigh h τ s,lowInterference ed h τ t e/τ
  let B (s : Finset E) : ℝ := if Bad s then 1 else 0
  let T (s t : Finset E) : ℝ :=
    (1/σ)*(L s t+L t s)+(2*(n:ℝ))*(B s+B t)
  have hP (s t : Finset E) :
      p s*p t*((actualDirtyComponents ed h τ σ Bad s t).card:ℝ)≤p s*p t*T s t := by
    by_cases hs0 : p s=0
    · simp [hs0]
    by_cases ht0 : p t=0
    · simp [ht0]
    have hs : 0<p s := lt_of_le_of_ne (hp.1 s) (Ne.symm hs0)
    have ht : 0<p t := lt_of_le_of_ne (hp.1 t) (Ne.symm ht0)
    have H := dirty_components_pointwise ed h τ σ Bad s t n (hcard s hs) (hcard t ht) hh hτ hσ
    apply mul_le_mul_of_nonneg_left (H.trans _) (mul_nonneg hs.le ht.le)
    have H1 :
        ((∑ e∈priceHigh h τ s,lowInterference ed h τ t e)+
          (∑ e∈priceHigh h τ t,lowInterference ed h τ s e))/(σ*τ) =
            (1/σ)*(L s t+L t s) := by
      simp only [L,← Finset.sum_div]
      field_simp [hσ.ne',hτ.ne']
      <;> ring
    rw [H1]
    unfold T B
    by_cases hS : Bad s <;> by_cases hT : Bad t <;> simp [hS,hT] <;> linarith [show 0≤(n:ℝ) by positivity]
  have HMean : independentMean p (fun s t => ((actualDirtyComponents ed h τ σ Bad s t).card:ℝ))
      ≤ independentMean p T := by
    unfold independentMean
    exact Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun t _ => hP s t))
  have hBE : (∑ s,p s*B s)≤ρ := by simpa only [B,mul_ite,mul_one,mul_zero] using hBad
  have hInt : independentMean p T =
      (1/σ)*(highLowLoss ed h τ p+highLowLoss ed h τ p)+
      (2*(n:ℝ))*((∑ s,p s*B s)+(∑ s,p s*B s)) := by
    unfold T
    rw [sample_mean_add,sample_mean_scale,sample_mean_scale,sample_mean_add,sample_mean_add]
    rw [independentMean_swap p L,sample_mean_left p hp.2.1 B]
    have H := independentMean_swap p (fun s _ => B s)
    rw [H,sample_mean_left p hp.2.1 B]
    rfl
  rw [hInt] at HMean
  calc
    _ ≤ (1/σ)*(highLowLoss ed h τ p+highLowLoss ed h τ p)+
      (2*(n:ℝ))*((∑ s,p s*B s)+(∑ s,p s*B s)) := HMean
    _ ≤ (1/σ)*(highLowLoss ed h τ p+highLowLoss ed h τ p)+(2*(n:ℝ))*(ρ+ρ) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hBE hBE) (by positivity)) _
    _ = _ := by ring

#print axioms dirty_components_mean
end
end FKS
