import Suite.FranklV10HeadAccounting
import Suite.FranklBinaryQueries

namespace FranklV10BinaryGrid
open Finset Real FranklThreshold FranklIndependentQueries FranklPivotPrice FranklV10RowGrid
  FranklV10HeadAccounting
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def active (m : V → ℕ) : Finset V := univ.filter (fun j => 1<m j)
def supportOf (m e : V → ℕ) : Finset V := (active m).filter (fun j => e j=1)

theorem supportOf_mem {m e : V → ℕ} {j : V} :
    j∈supportOf m e ↔ 1<m j ∧ e j=1 := by simp [supportOf,active]

theorem le_iff_support {m e x : V → ℕ} (h₂ : ∀ j,m j≤2)
    (he : admissible m e) (hx : admissible m x) : x≤e ↔ supportOf m e ⊆ supportOf m x := by
  constructor
  · intro ht j hj
    obtain ⟨hm,hj⟩ := supportOf_mem.mp hj
    exact supportOf_mem.mpr ⟨hm,le_antisymm ((ht j).trans_eq hj) (hx j).1⟩
  · intro ht j
    change x j≤e j
    obtain ⟨hx₁,hx₂⟩ := hx j
    obtain ⟨he₁,he₂⟩ := he j
    have hp := h₂ j
    by_cases h : 1<m j
    · by_cases heq : e j=1
      · have hh := (supportOf_mem.mp (ht (supportOf_mem.mpr ⟨h,heq⟩))).2
        omega
      · omega
    · omega

theorem grid_support_image {m : V → ℕ} (hm : ∀ j,1≤m j) :
    (grid m).image (supportOf m) = (active m).powerset := by
  ext X
  constructor
  · intro hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    exact mem_powerset.mpr (filter_subset _ _)
  · intro hX
    have hs := mem_powerset.mp hX
    let x : V → ℕ := fun j => if j∈X then 1 else m j
    have hx : x∈grid m := by
      apply mem_grid.mpr
      intro j
      by_cases hj : j∈X <;> simp [x,hj,hm j]
    refine mem_image.mpr ⟨x,hx,?_⟩
    ext j
    rw [supportOf_mem]
    constructor
    · rintro ⟨ha,hj⟩
      by_cases hh : j∈X
      · exact hh
      · simp [x,hh] at hj
        omega
    · intro hj
      have hh := (mem_filter.mp (hs hj)).2
      simp [x,hj,hh]

theorem binary_profiles_eq {m : V → ℕ} {Q : Finset (V → ℕ)}
    (hm : ∀ j,1≤m j) (h₂ : ∀ j,m j≤2) (hQ : ∀ e∈Q,admissible m e) :
    ((grid m).image (answers Q)).card =
      (FranklBinary.allProfiles (active m) (Q.image (supportOf m))).card := by
  have h := FranklQueryRestriction.relabel_profiles Q (grid m) (supportOf m)
    (fun x e => x≤e) (fun x A => A⊆supportOf m x)
    (by intro x hx e he; exact le_iff_support h₂ (hQ e he) (mem_grid.mp hx))
  unfold answers
  rw [h]
  unfold FranklBinary.allProfiles
  rw [← grid_support_image hm,image_image]
  rfl

theorem binary_visibility_eq {m e : V → ℕ} {i : V}
    (h₂ : ∀ j,m j≤2) (he : admissible m e) (hi : i∈supportOf m e) :
    visibility m i e = FranklBinary.weight (supportOf m e) := by
  let S := univ.erase i
  let A := supportOf m e
  have hprod (j : V) : (e j:ℝ)/(m j) = if j∈A then 1/2 else 1 := by
    have ⟨h₁,h₂'⟩ := he j
    have h₃ := h₂ j
    by_cases h : j∈A
    · obtain ⟨ha,hb⟩ := supportOf_mem.mp h
      have hc : m j=2 := by omega
      simp [h,hc,hb]
    · have h' : ¬(1<m j ∧ e j=1) := fun hh => h (supportOf_mem.mpr hh)
      have hc : e j=m j := by omega
      have hd : (m j:ℝ) ≠ 0 := by exact_mod_cast (show m j≠0 by omega)
      simp [h,hc,hd]
  unfold visibility FranklBinary.weight
  change (∏ j ∈ S,(e j:ℝ)/(m j)) = 2*((1:ℝ)/2)^A.card
  have heq : (∏ j ∈ S,(e j:ℝ)/(m j)) = ∏ j ∈ S,if j∈A then 1/2 else 1 :=
    prod_congr rfl (fun j _ => hprod j)
  rw [heq,← prod_filter]
  have hfilter : S.filter (fun j => j∈A) = A.erase i := by
    ext j; simp [S,mem_erase,and_comm]
  rw [hfilter,prod_const]
  have hc : A.card = (A.erase i).card+1 := by
    have hh : i∈A := hi
    rw [card_erase_of_mem hh]
    have hp := card_pos.mpr ⟨i,hh⟩
    omega
  conv_rhs => rw [hc,pow_succ]
  ring

/-- A product with all axes of size one or two, in the actual vector-query
representation (not an assumed relabeling to a binary model). -/
theorem binary_grid_harmonic {m : V → ℕ} {Q : Finset (V → ℕ)}
    (hm : ∀ j,1≤m j) (h₂ : ∀ j,m j≤2) (hQ : ∀ e∈Q,admissible m e) :
    harmonicScore Q m ≤ log ((grid m).image (answers Q)).card := by
  let H := (active m).filter (fun j => available Q ⟨j,1⟩)
  let E := fun j : V => supportOf m (chooseWitness Q m ⟨j,1⟩)
  let P := Q.image (supportOf m)
  have hsp (j : V) (hj : j∈H) := chooseWitness_spec (m := m) (mem_filter.mp hj).2
  have hH (j : V) (hj : j∈H) : j∈E j := by
    exact supportOf_mem.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).2,(hsp j hj).2.1⟩
  have h := FranklBinary.sdr_binary_for_queries (active m) H E P hH
    (by intro A hA; obtain ⟨e,he,rfl⟩ := mem_image.mp hA; exact filter_subset _ _)
    (fun j hj => mem_image_of_mem _ (hsp j hj).1)
  rw [binary_profiles_eq hm h₂ hQ]
  change _ ≤ log (FranklBinary.allProfiles (active m) P).card
  apply le_trans _ h
  unfold harmonicScore FranklBinary.total
  rw [mul_sum]
  change _ ≤ ∑ j ∈ (univ.filter (fun j => 1<m j)).filter (fun j => available Q ⟨j,1⟩),log 2*FranklBinary.weight (E j)
  rw [sum_filter,sum_filter]
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  have h₁ := hm j
  have hj := h₂ j
  by_cases ha : available Q ⟨j,1⟩
  · by_cases h2 : m j=2
    · have hjH : j∈H := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,ha⟩
      have hw := hsp j hjH
      have he := binary_visibility_eq h₂ (hQ _ hw.1) (hH j hjH)
      simp only [active,mem_filter,mem_univ,true_and] at hjH
      have hi : j∈active m := mem_filter.mpr ⟨mem_univ _,by omega⟩
      rw [h2,show Ico 1 2 = ({1}:Finset ℕ) by decide,sum_singleton,hw.2.2,he]
      simp [hi,ha,h2]
      norm_num [E]
    · have h1 : m j=1 := by omega
      simp [h1,active]
  · have hz : maximalVisibility Q m j 1=0 := by
      unfold maximalVisibility
      have hh : ¬(Q.filter (fun e => e j=1)).Nonempty := ha
      rw [dif_neg hh]
    by_cases h2 : m j=2
    · rw [h2,show Ico 1 2 = ({1}:Finset ℕ) by decide,sum_singleton,hz]
      simp [ha]
    · have h1 : m j=1 := by omega
      simp [h1,active]

end
end FranklV10BinaryGrid
#print axioms FranklV10BinaryGrid.binary_grid_harmonic
