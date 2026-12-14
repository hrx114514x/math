import Suite.PrattV14Trace
import Suite.PrattV14QueuePotential
import Suite.PrattV14Descendants

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000

def phiAt (n i : ℕ) : ℕ := (Nat.totient^[i]) n

theorem phiAt_step (n i : ℕ) : phiAt n (i+1)= (phiAt n i).totient :=
  Function.iterate_succ_apply' _ _ _

theorem phiAt_pos {n : ℕ} (hn : 0<n) (i : ℕ) : 0<phiAt n i := by
  induction i with
  | zero => exact hn
  | succ i ih => rw [phiAt_step]; exact Nat.totient_pos.mpr ih

theorem phiAt_le (n i : ℕ) : phiAt n i ≤ n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [phiAt_step]; exact (Nat.totient_le _).trans ih

def phiActive (n i p : ℕ) : Prop := p∈(phiAt n i).primeFactors

instance (n i p : ℕ) : Decidable (phiActive n i p) := inferInstanceAs (Decidable (_ ∈ (phiAt n i).primeFactors))

def phiLife (n k p : ℕ) : ℕ := ((Finset.range (k+1)).filter (fun j => phiActive n j p)).card

def initialHeight (n : ℕ) : ℕ := 1 + n.primeFactors.sup height

theorem phiActive_prime {n i p : ℕ} (hp : phiActive n i p) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

theorem phiActive_le {n i p : ℕ} (hp : phiActive n i p) : p ≤ n :=
  (Nat.le_of_mem_primeFactors hp).trans (phiAt_le n i)

theorem phiQueue_log_budget_step {n : ℕ} (hn : 0<n) (K : ℕ) :
    queuePotential (phiAt n K) + ∑ j ∈ Finset.range K,
      ∑ p ∈ (phiAt n j).primeFactors, Real.log p ≤ queuePotential n := by
  induction K with
  | zero => simp [phiAt]
  | succ j ih =>
    rw [Finset.sum_range_succ,phiAt_step]
    have hh := queuePotential_step (phiAt_pos hn j).ne'
    linarith only [ih,hh]

theorem phiActive_sum_log_exchange (n k : ℕ) :
    ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, (phiLife n k p:ℝ)*Real.log p =
      ∑ j ∈ Finset.range (k+1), ∑ p ∈ (phiAt n j).primeFactors, Real.log p := by
  classical
  let S := (Finset.range (n+1)).filter Nat.Prime
  change ∑ p ∈ S, (phiLife n k p:ℝ)*Real.log p = _
  have hsub (j : ℕ) : (phiAt n j).primeFactors ⊆ S := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have H := phiActive_le (show phiActive n j p from hp); omega),Nat.prime_of_mem_primeFactors hp⟩
  have hsum (p : ℕ) :
      (phiLife n k p:ℝ)*Real.log p =
        ∑ j ∈ Finset.range (k+1), if phiActive n j p then Real.log p else 0 := by
    rw [← Finset.sum_filter]
    simp [phiLife,nsmul_eq_mul]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  have HS : S.filter (fun p => phiActive n j p) = (phiAt n j).primeFactors := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun hp => ⟨hsub j hp,hp⟩⟩
  rw [HS]

theorem phiLifetime_budget {n : ℕ} (hn : 0<n) (k : ℕ) :
    ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, (phiLife n k p:ℝ)*Real.log p ≤
      (initialHeight n:ℝ) * Real.log n := by
  rw [phiActive_sum_log_exchange]
  have H := phiQueue_log_budget_step hn (k+1)
  have H' := queuePotential_nonneg (phiAt n (k+1))
  have H'' := queuePotential_initial n (initialHeight n) (fun p hp => by
    have U := Finset.le_sup (f:=height) hp
    unfold initialHeight
    omega)
  linarith only [H,H',H'']

theorem phiActive_long_descendant {n : ℕ} (hn : 0<n) (k q : ℕ) (hq : phiActive n k q) :
    ∃ p, p.Prime ∧ p ≤ n ∧ k+1 ≤ initialHeight n*phiLife n k p ∧ q ∈ descendantLabels p := by
  have hstep (i p : ℕ) (hp : phiActive n (i+1) p) :
      phiActive n i p ∨ ∃ r, phiActive n i r ∧ p ∈ children r := by
    unfold phiActive at hp
    rw [phiAt_step] at hp
    exact parent_of_totient_prime (phiAt_pos hn i).ne' hp
  have hinit (p : ℕ) (hp : phiActive n 0 p) : height p+1 ≤ initialHeight n := by
    have H := Finset.le_sup (f:=height) (show p∈n.primeFactors from hp)
    unfold initialHeight
    omega
  obtain ⟨f,hf,hA,hC,j,hj,hL⟩ := queue_has_long_ancestor (phiActive n)
    (fun p r => p∈children r) height hstep (fun _ _ h => child_height_strict h)
    (initialHeight n) hinit k q hq
  refine ⟨f j,phiActive_prime (hA j hj),phiActive_le (hA j hj),hL,?_⟩
  rw [← hf]
  exact trace_descendantLabels f k hC j hj

/-- Exact unconditional finite deterministic late-stage bound in
    pressure/iterates.tex §4; the normalization makes the constant explicit. -/
theorem totient_late_queue_unconditional {n : ℕ} (hn : 0<n) (k : ℕ) :
    ((k+1 : ℕ):ℝ)*((phiAt n k).primeFactors.card:ℝ) ≤
      (2/Real.log 2)*(initialHeight n:ℝ)^2*Real.log n := by
  classical
  let S := (Finset.range (n+1)).filter Nat.Prime
  let B := S.filter (fun p => k + 1 ≤ initialHeight n * phiLife n k p)
  have hS : (phiAt n k).primeFactors ⊆ B.biUnion descendantLabels := by
    intro q hq
    obtain ⟨p,hp,hpn,hLong,hDesc⟩ := phiActive_long_descendant hn k q hq
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩,hLong⟩,hDesc⟩
  have hct : (phiAt n k).primeFactors.card ≤ ∑ p ∈ B,(descendantLabels p).card :=
    (Finset.card_le_card hS).trans Finset.card_biUnion_le
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ 2/Real.log 2 := div_nonneg (by norm_num) h₂.le
  have hH : 0 ≤ (initialHeight n:ℝ) := by positivity
  have hdom : (∑ p ∈ B, (phiLife n k p:ℝ)*Real.log p) ≤
      (initialHeight n:ℝ)*Real.log n := by
    apply le_trans _ (phiLifetime_budget hn k)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p hp _
    have hpp := (Finset.mem_filter.mp hp).2.one_lt
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hpp.le))
  calc
    _ ≤ ((k+1:ℕ):ℝ)*(∑ p ∈ B,(descendantLabels p).card : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hct) (by positivity)
    _ = ∑ p ∈ B, ((k+1:ℕ):ℝ)*((descendantLabels p).card:ℝ) := by
      push_cast
      rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ B, ((2/Real.log 2)*(initialHeight n:ℝ))*((phiLife n k p:ℝ)*Real.log p) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hS,hLong⟩ := Finset.mem_filter.mp hp
      have hP := (Finset.mem_filter.mp hS).2
      have HL : ((k+1:ℕ):ℝ) ≤ (initialHeight n:ℝ)*(phiLife n k p:ℝ) := by exact_mod_cast hLong
      have HC := descendantLabels_log_bound p hP
      have hmul := mul_le_mul HL HC (by positivity : 0≤((descendantLabels p).card:ℝ)) (by positivity :
        0≤(initialHeight n:ℝ)*(phiLife n k p:ℝ))
      convert hmul using 1 <;> ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have H := mul_le_mul_of_nonneg_left hdom (mul_nonneg hC hH)
      convert H using 1 <;> ring

#print axioms phiLifetime_budget
#print axioms phiActive_long_descendant
#print axioms totient_late_queue_unconditional
end
end Pratt
