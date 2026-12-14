import Suite.FranklV10RowGrid
import Suite.FranklPivotPrice
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace FranklV10HeadAccounting
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklPivotPrice
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Head (V : Type*) := Sigma (fun _ : V => ℕ)

def heads (m : V → ℕ) : Finset (Head V) := univ.sigma (fun j => Ico 1 (m j))

theorem mem_heads {m : V → ℕ} {a : Head V} :
    a∈heads m ↔ 1≤a.2 ∧ a.2<m a.1 := by simp [heads]

def available (Q : Finset (V → ℕ)) (a : Head V) :=
  (Q.filter (fun e => e a.1=a.2)).Nonempty

def chooseWitness (Q : Finset (V → ℕ)) (m : V → ℕ) (a : Head V) : V → ℕ :=
  if h : available Q a then (exists_mem_eq_sup' h (visibility m a.1)).choose else m

theorem chooseWitness_spec {Q : Finset (V → ℕ)} {m : V → ℕ} {a : Head V}
    (ha : available Q a) :
    chooseWitness Q m a ∈ Q ∧ chooseWitness Q m a a.1=a.2 ∧
    maximalVisibility Q m a.1 a.2 = visibility m a.1 (chooseWitness Q m a) := by
  have han := ha
  unfold available at han
  rw [chooseWitness,dif_pos ha,maximalVisibility,dif_pos han]
  have h := (exists_mem_eq_sup' ha (visibility m a.1)).choose_spec
  exact ⟨(mem_filter.mp h.1).1,(mem_filter.mp h.1).2,h.2⟩

theorem score_as_heads (Q : Finset (V → ℕ)) (m : V → ℕ) :
    harmonicScore Q m = ∑ a ∈ heads m, harmonic a.2 * maximalVisibility Q m a.1 a.2 := by
  unfold harmonicScore heads harmonic
  rw [sum_sigma]

theorem head_nonneg (Q : Finset (V → ℕ)) (m : V → ℕ) (a : Head V) (ha : a∈heads m) :
    0≤harmonic a.2 * maximalVisibility Q m a.1 a.2 := by
  have hp : (0:ℝ)<a.2 := by exact_mod_cast (mem_heads.mp ha).1
  apply mul_nonneg (harmonic_pos hp).le
  unfold maximalVisibility
  split_ifs with h
  · obtain ⟨e,_,he⟩ := exists_mem_eq_sup' h (visibility m a.1)
    rw [he]
    unfold visibility
    positivity
  · simp

theorem visibility_project_factor {m e : V → ℕ} {i j : V} (h : j≠i) :
    visibility m j e =
      (e i:ℝ)/(m i) * visibility (rowDims m i) j (project i e) := by
  unfold visibility
  change (∏ l ∈ univ.erase j,(e l:ℝ)/(m l)) =
    ((e i:ℝ)/(m i))*(∏ l ∈ univ.erase j, (project i e l:ℝ)/(rowDims m i l))
  let S : Finset V := univ.erase j
  have hi : i∈S := mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩
  change (∏ l ∈ S,(e l:ℝ)/(m l)) =
    ((e i:ℝ)/(m i))*(∏ l ∈ S, (project i e l:ℝ)/(rowDims m i l))
  rw [← S.prod_erase_mul (fun l => (e l:ℝ)/(m l)) hi,
    ← S.prod_erase_mul (fun l => (project i e l:ℝ)/(rowDims m i l)) hi]
  have he : (∏ l ∈ S.erase i,(project i e l:ℝ)/(rowDims m i l)) =
       ∏ l ∈ S.erase i,(e l:ℝ)/(m l) := by
    apply prod_congr rfl
    intro l hl
    simp [project,rowDims,Function.update_of_ne (ne_of_mem_erase hl)]
  rw [he]
  simp [project,rowDims,mul_comm]

def nonpivot (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) : Finset (Head V) :=
  (heads m).filter (fun a => a.1 ≠ i ∧ available Q a)

def condWeight (Q : Finset (V → ℕ)) (m : V → ℕ) (i : V) (a : Head V) :=
  harmonic a.2 * visibility (rowDims m i) a.1 (project i (chooseWitness Q m a))

def kept (Q : Finset (V → ℕ)) (m b : V → ℕ) (i : V) (h : ℕ) :=
  (nonpivot Q m i).filter (fun a => h < chooseWitness Q m a i ∧ a.2 < b a.1)

theorem condWeight_nonneg {Q : Finset (V → ℕ)} {m : V → ℕ} {i : V} {a : Head V}
    (ha : a∈nonpivot Q m i) : 0≤condWeight Q m i a := by
  have hp : (0:ℝ)<a.2 := by exact_mod_cast (mem_heads.mp (mem_filter.mp ha).1).1
  unfold condWeight
  apply mul_nonneg (harmonic_pos hp).le
  unfold visibility
  positivity

/-- The smaller box's actual harmonic score dominates all the surviving
nonpivot heads. Distinct original heads stay distinct; projected queries
can coincide without inflating counts. -/
theorem kept_le_row_score {Q : Finset (V → ℕ)} {m b : V → ℕ} {i : V} {h : ℕ}
    (hb : ∀ l,1≤b l) (hbm : b≤m) (hQ : ∀ e∈Q, admissible m e) :
    (∑ a ∈ kept Q m b i h, condWeight Q m i a) ≤
      harmonicScore (rowQueries Q h i b) (rowDims b i) := by
  rw [score_as_heads]
  let R := kept Q m b i h
  have hsub : R ⊆ heads (rowDims b i) := by
    intro a ha
    obtain ⟨hn,⟨_,hk⟩⟩ := mem_filter.mp ha
    obtain ⟨ha',⟨hi,_⟩⟩ := mem_filter.mp hn
    apply mem_heads.mpr
    exact ⟨(mem_heads.mp ha').1,by simpa [rowDims,Function.update_of_ne hi] using hk⟩
  calc
    _ ≤ ∑ a ∈ R, harmonic a.2 * maximalVisibility (rowQueries Q h i b) (rowDims b i) a.1 a.2 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hn,⟨ht,hk⟩⟩ := mem_filter.mp ha
      obtain ⟨ha',⟨hi,haQ⟩⟩ := mem_filter.mp hn
      have hw := chooseWitness_spec (m := m) haQ
      unfold condWeight
      apply mul_le_mul_of_nonneg_left _ (harmonic_pos (by exact_mod_cast (mem_heads.mp ha').1)).le
      exact row_witness_lower hb hbm hw.1 (hQ _ hw.1) hi ht hw.2.1 hk
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun a ha _ => head_nonneg _ _ _ ha)

end
end FranklV10HeadAccounting
#print axioms FranklV10HeadAccounting.chooseWitness_spec
#print axioms FranklV10HeadAccounting.visibility_project_factor
#print axioms FranklV10HeadAccounting.kept_le_row_score
