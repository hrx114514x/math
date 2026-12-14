import Suite.FranklV10WeightedBinary
import Suite.FranklV10GridAverage
import Suite.FranklV10BinaryGrid

namespace FranklV10WeightedBinaryGrid
open Finset Real FranklThreshold FranklIndependentQueries FranklV10RowGrid FranklV10BinaryGrid
  FranklV10HeadAccounting FranklV10GridAverage FranklV10WeightedBinary FranklV10WeightedRow
  FranklV10PartitionCoarsen FranklV10WeightedField
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def fromSupport (m : V→ℕ) (A : Finset V) : V→ℕ :=
  fun j => if j∈A then 1 else m j

theorem fromSupport_antitone (m : V→ℕ) (hm : ∀ j,1≤m j) : Antitone (fromSupport m) := by
  intro A B h j
  by_cases hj : j∈A
  · simp [fromSupport,hj,h hj]
  · by_cases hb : j∈B <;> simp [fromSupport,hj,hb,hm j]

theorem fromSupport_round_trip {m x : V→ℕ} (h₂ : ∀ j,m j≤2) (hx : admissible m x) :
    fromSupport m (supportOf m x)=x := by
  ext j
  have h := hx j
  have hh := h₂ j
  unfold fromSupport
  by_cases he : j∈supportOf m x
  · rw [if_pos he]
    exact (supportOf_mem.mp he).2.symm
  · rw [if_neg he]
    have hne : ¬(1<m j ∧ x j=1) := fun hh => he (supportOf_mem.mpr hh)
    omega

theorem supportOf_injOn {m : V→ℕ} (h₂ : ∀ j,m j≤2) :
    Set.InjOn (supportOf m) (grid m) := by
  intro x hx y hy he
  have hh := congrArg (fromSupport m) he
  rwa [fromSupport_round_trip h₂ (mem_grid.mp hx),fromSupport_round_trip h₂ (mem_grid.mp hy)] at hh

theorem mean_eq_binary (m : V→ℕ) (hm : ∀ j,1≤m j) (h₂ : ∀ j,m j≤2) (f : (V→ℕ)→ℝ) :
    mean m f = powerMean (active m) (f∘fromSupport m) := by
  unfold mean powerMean
  rw [← grid_support_image hm,sum_image (supportOf_injOn h₂),card_image_of_injOn (supportOf_injOn h₂)]
  congr 1
  apply sum_congr rfl
  intro x hx
  simp [fromSupport_round_trip h₂ (mem_grid.mp hx)]

theorem weighted_binary_grid_harmonic {m : V→ℕ} {Q : Finset (V→ℕ)}
    (hm : ∀ j,1≤m j) (h₂ : ∀ j,m j≤2) (hQ : ∀ e∈Q,admissible m e)
    (f : (V→ℕ)→ℝ) (hf : Antitone f) :
    harmonicScore Q m+mean m f ≤ log (partition (grid m) (answers Q) f) := by
  let H := (active m).filter (fun j => available Q ⟨j,1⟩)
  let E := fun j : V => supportOf m (chooseWitness Q m ⟨j,1⟩)
  let φ : Finset V→ℝ := f∘fromSupport m
  let g := fun A : Finset (V→ℕ) => H.filter (fun j => chooseWitness Q m ⟨j,1⟩∈A)
  have hsp (j : V) (hj : j∈H) := chooseWitness_spec (m := m) (mem_filter.mp hj).2
  have hH (j : V) (hj : j∈H) : j∈E j := by
    exact supportOf_mem.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).2,(hsp j hj).2.1⟩
  have hE (j : V) (hj : j∈H) : E j⊆active m := filter_subset _ _
  have hg : Monotone φ := fun A B hAB => hf (fromSupport_antitone m hm hAB)
  have hW := weighted_sdr_binary (active m) H E hH hE φ hg
  have hc : harmonicScore Q m=log 2*FranklBinary.total H E := by
    unfold harmonicScore FranklBinary.total
    rw [mul_sum]
    change _ = ∑ j ∈ (univ.filter (fun j => 1<m j)).filter (fun j => available Q ⟨j,1⟩),
      log 2*FranklBinary.weight (E j)
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro j _
    have h₁ := hm j
    have hj := h₂ j
    by_cases ha : available Q ⟨j,1⟩
    · by_cases h2 : m j=2
      · have hjH : j∈H := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,ha⟩
        have hw := hsp j hjH
        have he := binary_visibility_eq h₂ (hQ _ hw.1) (hH j hjH)
        rw [h2,show Ico 1 2 = ({1}:Finset ℕ) by decide,sum_singleton,hw.2.2,he]
        simp [ha,h2]
        norm_num [E]
      · have h1 : m j=1 := by omega
        simp [h1]
    · have hz : maximalVisibility Q m j 1=0 := by
        unfold maximalVisibility
        have hh : ¬(Q.filter (fun e => e j=1)).Nonempty := ha
        rw [dif_neg hh]
      by_cases h2 : m j=2
      · rw [h2,show Ico 1 2 = ({1}:Finset ℕ) by decide,sum_singleton,hz]
        simp [ha]
      · have h1 : m j=1 := by omega
        simp [h1]
  have hh : partition (active m).powerset (FranklBinary.profile H E) φ =
      partition (grid m) (g∘answers Q) f := by
    rw [← grid_support_image hm,partition_image]
    have hp (x : V→ℕ) (hx : x∈grid m) :
        (FranklBinary.profile H E ∘ supportOf m) x = (g∘answers Q) x := by
      ext j
      simp only [Function.comp_apply,FranklBinary.profile,g,mem_filter,answers]
      by_cases h : j∈H
      · have hw := hsp j h
        have he := le_iff_support h₂ (hQ _ hw.1) (mem_grid.mp hx)
        simp [h,hw.1,E,he]
      · simp [h]
    have hF (x : V→ℕ) (hx : x∈grid m) : (φ∘supportOf m) x=f x := by
      simp [φ,fromSupport_round_trip h₂ (mem_grid.mp hx)]
    rw [partition_congr_field _ _ _ _ hF]
    exact FranklV10PartitionRelabel.partition_relabel _ _ _ _
      (fun x hx y hy => by rw [hp x hx,hp y hy])
  rw [hh] at hW
  have htarget := hW.trans (partition_coarsen (grid m) (answers Q) g f)
  rw [hc,mean_eq_binary m hm h₂ f]
  have hlog := log_le_log (exp_pos _) htarget
  simpa [φ,log_exp] using hlog

end
end FranklV10WeightedBinaryGrid
#print axioms FranklV10WeightedBinaryGrid.weighted_binary_grid_harmonic
