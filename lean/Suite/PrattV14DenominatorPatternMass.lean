import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {I P : Type*} [Fintype I] [LinearOrder I] [Fintype P] [DecidableEq P]

def firstFrequencyOccurrence (f : I→P) (i : I) : I :=
  (Finset.univ.filter (fun j => f j=f i)).min' ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

theorem firstFrequencyOccurrence_label (f : I→P) (i : I) :
    f (firstFrequencyOccurrence f i)=f i := by
  let s := Finset.univ.filter (fun j => f j=f i)
  have hm : firstFrequencyOccurrence f i ∈ s :=
    Finset.min'_mem s ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  exact (Finset.mem_filter.mp hm).2

theorem firstFrequencyOccurrence_same (f : I→P) {i j : I} (h : f i=f j) :
    firstFrequencyOccurrence f i=firstFrequencyOccurrence f j := by
  unfold firstFrequencyOccurrence
  simp only [h]

theorem firstFrequencyOccurrence_idempotent (f : I→P) (i : I) :
    firstFrequencyOccurrence f (firstFrequencyOccurrence f i)=firstFrequencyOccurrence f i :=
  firstFrequencyOccurrence_same _ (firstFrequencyOccurrence_label _ _)

def frequencyLabelEncoding (f : I→P) (i : I) : Option P :=
  if firstFrequencyOccurrence f i=i then some (f i) else none

def paddingWeight (w : P→ℝ) : Option P→ℝ
  | none => 1
  | some p => w p

theorem frequency_pattern_encoding_injective :
    Function.Injective (fun f : I→P => (firstFrequencyOccurrence f,frequencyLabelEncoding f)) := by
  intro f g h
  have hFirst := congrArg Prod.fst h
  have hPay := congrArg Prod.snd h
  funext i
  let j := firstFrequencyOccurrence f i
  have hGj : firstFrequencyOccurrence g i=j := (congrFun hFirst i).symm
  have hfJ : firstFrequencyOccurrence f j=j := firstFrequencyOccurrence_idempotent f i
  have hgJ : firstFrequencyOccurrence g j=j := (congrFun hFirst j).symm.trans hfJ
  have H := congrFun hPay j
  change frequencyLabelEncoding f j=frequencyLabelEncoding g j at H
  simp only [frequencyLabelEncoding,if_pos hfJ,if_pos hgJ,Option.some.injEq] at H
  exact (firstFrequencyOccurrence_label f i).symm.trans
    (H.trans (hGj ▸ firstFrequencyOccurrence_label g i))

theorem frequency_pattern_weight (w : P→ℝ) (f : I→P) :
    (∏ p∈(Finset.univ : Finset I).image f,w p) =
      ∏ i : I,paddingWeight w (frequencyLabelEncoding f i) := by
  classical
  let R : Finset I := Finset.univ.filter (fun i => firstFrequencyOccurrence f i=i)
  have HImg : R.image f=(Finset.univ : Finset I).image f := by
    ext p
    constructor
    · rintro hp
      rcases Finset.mem_image.mp hp with ⟨i,hi,rfl⟩
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    · intro hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image.mpr ⟨firstFrequencyOccurrence f i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,firstFrequencyOccurrence_idempotent f i⟩,
        firstFrequencyOccurrence_label f i⟩
  have hInj : Set.InjOn f (↑R : Set I) := by
    intro i hi j hj H
    rw [← (Finset.mem_filter.mp hi).2,← (Finset.mem_filter.mp hj).2]
    exact firstFrequencyOccurrence_same f H
  rw [← HImg,Finset.prod_image (fun _ hi _ hj H=>hInj hi hj H)]
  unfold R
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases H : firstFrequencyOccurrence f i=i <;> simp [frequencyLabelEncoding,paddingWeight,H]

/-- Distinct prime labels are charged only once, however often they repeat.
    Each equality-pattern has a canonical map to first occurrences, and
    padded labels have a genuine exact product weight. Summing in the
    larger independent space gives the source's partition overcount. -/
theorem denominator_pattern_mass_bound (w : P→ℝ) (hw : ∀ p,0≤w p) :
    (∑ f : I→P, ∏ p∈(Finset.univ : Finset I).image f,w p) ≤
      (Fintype.card I:ℝ)^(Fintype.card I)*(1+∑ p,w p)^(Fintype.card I) := by
  classical
  let H (f : I→P) := (firstFrequencyOccurrence f,frequencyLabelEncoding f)
  let z (a : (I→I) × (I→Option P)) : ℝ := ∏ i,paddingWeight w (a.2 i)
  have hz (a : (I→I) × (I→Option P)) : 0≤z a :=
    Finset.prod_nonneg (fun i _ => by cases a.2 i <;> simp [paddingWeight,hw])
  have HE : ∑ f : I→P, ∏ p∈(Finset.univ : Finset I).image f,w p =
      ∑ a∈(Finset.univ : Finset (I→P)).image H,z a := by
    rw [Finset.sum_image (fun _ _ _ _ H=>frequency_pattern_encoding_injective H)]
    apply Finset.sum_congr rfl
    intro f _
    exact frequency_pattern_weight w f
  rw [HE]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hz x)).trans_eq
  rw [Fintype.sum_prod_type]
  have Hprod : (∑ a : I→Option P, ∏ i,paddingWeight w (a i)) =
      (1+∑ p,w p)^(Fintype.card I) := by
    rw [← Fintype.prod_sum]
    simp [paddingWeight,Fintype.sum_option]
  simp only [z,Hprod,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]

#print axioms frequency_pattern_encoding_injective
#print axioms denominator_pattern_mass_bound
end
end Pratt
