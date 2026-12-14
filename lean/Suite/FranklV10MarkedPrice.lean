import Suite.FranklV10MarkedBudget
import Suite.FranklBinaryGapScalar
import Suite.FranklV10ExceptionalGap

namespace FranklV10MarkedPrice
open Finset Real FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax FranklV10Minimal
  FranklV10MarkedIndex FranklV10MarkedBudget
open scoped Classical
noncomputable section

theorem marked_price {n M : ℕ} {c : ℕ → ℝ}
    (hM : 0<M) (hbin : ∀ j<M-1, c j=0 ∨ c j=1) :
    (∑ j ∈ range (M-1),charge n ((j:ℝ)+1) (c j)) =
      ∑ a ∈ Ico 1 (rows M c), harmonic ((a:ℝ) + ∑ b ∈ range a,(gap M c b:ℝ)) := by
  let r := rows M c
  have hp : 0<r := rows_pos hM
  let R := (range (r-1)).image (mark M c)
  have hR : R = (range (M-1)).filter (fun j => c j=1) := by
    ext j
    constructor
    · intro hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      have ha' : a<r-1 := mem_range.mp ha
      have ht := mark_lt ha' (show r-1<r by omega)
      rw [mark_last hM] at ht
      exact mem_filter.mpr ⟨mem_range.mpr ht,mark_coeff_one ha'⟩
    · intro hj
      obtain ⟨hj,hc⟩ := mem_filter.mp hj
      have hh := mem_range.mp hj
      obtain ⟨b,hb,he⟩ := mark_surj (M := M) (c := c)
        (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr hc⟩)
      have h' : b<r-1 := by
        have hb' : b<r := hb
        by_cases h : b<r-1
        · exact h
        exfalso
        have hlast : b=rows M c-1 := by change b=r-1; omega
        rw [hlast,mark_last hM] at he
        omega
      exact mem_image.mpr ⟨b,mem_range.mpr h',he⟩
  calc
    _ = ∑ j ∈ range (M-1), if c j=1 then harmonic ((j:ℝ)+1) else 0 := by
      apply sum_congr rfl
      intro j hj
      rcases hbin _ (mem_range.mp hj) with h | h <;> simp [h,charge]
    _ = ∑ j ∈ R, harmonic ((j:ℝ)+1) := by rw [hR,sum_filter]
    _ = ∑ a ∈ range (r-1), harmonic (((mark M c a):ℝ)+1) := by
      dsimp [R]
      rw [sum_image (mark_injOn_range (show r-1≤r by omega))]
    _ = _ := by
      apply sum_bij (fun a _ => a+1)
      · intro a ha
        have h := mem_range.mp ha
        exact mem_Ico.mpr ⟨by omega,show a+1<r by omega⟩
      · intro a ha b hb h
        omega
      · intro b hb
        obtain ⟨hb₁,hb₂⟩ := mem_Ico.mp hb
        change b<r at hb₂
        exact ⟨b-1,mem_range.mpr (by omega),by omega⟩
      · intro a ha
        have hh := mem_range.mp ha
        have he := mark_eq_ordinal_gap (M := M) (c := c) (show a<r by omega)
        have he' : (mark M c a:ℝ) = (a:ℝ)+∑ b ∈ range (a+1),(gap M c b:ℝ) := by
          exact_mod_cast he
        congr 1
        push_cast
        linarith

theorem numeric_gap_bound {r N : ℕ} (hr : 0<r) (d : ℕ → ℕ) (e : ℕ)
    (he : e=0 ∨ e=1) (hN : r + (∑ a ∈ range r,d a) + e = N) :
    ((∑ a ∈ range r, (d a:ℝ)*(-log ((a:ℝ)+1)))/(N:ℝ)) +
      ∑ k ∈ Ico 1 r, harmonic ((k:ℝ) + ∑ a ∈ range k,(d a:ℝ)) ≤
      (((r:ℝ)+e)/N)*log (r:ℝ) := by
  let D := ∑ a ∈ range r,d a
  have hD : (D:ℝ) = ∑ a ∈ range r,(d a:ℝ) := by dsimp [D]; push_cast; rfl
  have hN' : (r:ℝ)+(D:ℝ)+(e:ℝ)=N := by exact_mod_cast hN
  by_cases h : 0<D
  · have hp : 0 < ∑ a ∈ range r,(d a:ℝ) := by rw [← hD]; exact_mod_cast h
    rw [sum_div]
    simp only [mul_div_assoc]
    rcases he with rfl | rfl
    · have hh := FranklBinaryGapScalar.binary_gap_objective r hr (fun a => (d a:ℝ))
        (fun _ _ => by positivity) hp
      dsimp only at hh
      change (r:ℝ)+(D:ℝ)+((0:ℕ):ℝ)=N at hN'
      simp only [Nat.cast_zero,add_zero] at hN' ⊢
      rwa [← hD,hN'] at hh
    · have hh := FranklV10ExceptionalGap.exceptional_gap_objective r hr
        (fun a => (d a:ℝ)) (fun _ _ => by positivity) hp
      dsimp only at hh
      simp only [Nat.cast_one] at hN' ⊢
      rwa [← hD,hN'] at hh
  · have hd : D=0 := by omega
    have hz (a : ℕ) (ha : a<r) : d a=0 := by
      have hh : d a ≤ D := single_le_sum (fun (i:ℕ) _ => Nat.zero_le (d i)) (mem_range.mpr ha)
      omega
    have hsum : ∑ a ∈ range r,(d a:ℝ)*(-log ((a:ℝ)+1))=0 := by
      apply sum_eq_zero; intro a ha; simp [hz a (mem_range.mp ha)]
    have hs (k : ℕ) (hk : k∈Ico 1 r) : ∑ a ∈ range k,(d a:ℝ)=0 := by
      apply sum_eq_zero
      intro a ha
      simp [hz a ((mem_range.mp ha).trans (mem_Ico.mp hk).2)]
    rw [hsum,zero_div,zero_add]
    have hg := sum_congr (rfl : Ico 1 r = Ico 1 r)
      (fun k hk => congrArg harmonic (show (k:ℝ)+∑ a ∈ range k,(d a:ℝ) = (k:ℝ)+0 by rw [hs k hk]))
    rw [hg,FranklGapTelescoping.harmonic_Ico_shift _ _ 0 (by decide) hr le_rfl]
    norm_num at hN' ⊢
    rw [hd,Nat.cast_zero,add_zero] at hN'
    rw [hN',div_self (by exact_mod_cast (show N ≠ 0 by dsimp [D] at *; omega)),one_mul]

end
end FranklV10MarkedPrice
#print axioms FranklV10MarkedPrice.marked_price
#print axioms FranklV10MarkedPrice.numeric_gap_bound
