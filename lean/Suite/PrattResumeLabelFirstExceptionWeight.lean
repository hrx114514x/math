import Suite.PrattResumeLabelFirstReal
import Suite.PrattResumeLabelPrimeLogWindow

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem pratt_label_shift_multiples_count (N q : ℕ) (hq : 0<q) :
    (((Finset.Icc 2 N).filter (fun p=>q∣p-1)).card:ℝ)≤(N:ℝ)/q := by
  let S := (Finset.Icc 2 N).filter (fun p=>q∣p-1)
  let R := Finset.Icc 1 (N/q)
  let f (p : ℕ) := (p-1)/q
  have hEq (p : ℕ) (hp : p∈S) : f p*q=p-1 :=
    Nat.div_mul_cancel (Finset.mem_filter.mp hp).2
  have hInj : Set.InjOn f ↑S := by
    intro p hp r hr H
    have E₁ := hEq p hp
    have E₂ := hEq r hr
    have hp₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hr₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    rw [H] at E₁
    omega
  have hSub : S.image f⊆R := by
    intro m hm
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hm
    obtain ⟨hP,hd⟩:=Finset.mem_filter.mp hp
    obtain ⟨hp₂,hpN⟩:=Finset.mem_Icc.mp hP
    have h₁ : 1≤f p := by
      have E := hEq p hp
      by_contra h
      have H : f p=0 := by omega
      rw [H,zero_mul] at E
      omega
    have h₂ : f p≤N/q := Nat.div_le_div_right (by omega)
    exact Finset.mem_Icc.mpr ⟨h₁,h₂⟩
  have H := (Finset.card_image_of_injOn hInj).symm.le.trans (Finset.card_le_card hSub)
  have HR : R.card=N/q := by simp [R,Nat.card_Icc]
  rw [HR] at H
  refine (Nat.cast_le.mpr H).trans ?_
  apply (le_div_iff₀ (by exact_mod_cast hq : (0:ℝ)<q)).mpr
  exact_mod_cast Nat.div_mul_le_self N q

/-- Genuinely weighted absolute deletion estimate on all original
prime-child incidences below N, with no arithmetic distribution input. -/
theorem pratt_label_first_exceptional_weight (N : ℕ) (E : Finset ℕ) (f : ℕ→ℝ) (C : ℝ)
    (hC : 0≤C) (hE : ∀ q∈E,q.Prime) (hf : ∀ q∈E,|f q|≤C*Real.log (q:ℝ)) :
    |prattLabelFirstPrefix N (fun q=>if q∈E then f q else 0)|≤
      C*(N:ℝ)*(∑ q∈E,prattLabelPrimeLogWeight q) := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let W (q : ℕ) := if q∈E then f q else 0
  have hInner (p : ℕ) (hp₀ : 0<p) :
      (∑ q∈(p-1).divisors.filter Nat.Prime,W q)=
        ∑ q∈E,if q∣p-1 ∧ p≠1 then f q else 0 := by
    let D := (p-1).divisors.filter Nat.Prime
    have HE : (∑ q∈D,W q)=∑ q∈D.filter (fun q=>q∈E),f q := (Finset.sum_filter _ _).symm
    rw [HE,←Finset.sum_filter]
    congr 1
    ext q
    simp only [D,Finset.mem_filter,Nat.mem_divisors,Nat.sub_ne_zero_iff_lt]
    constructor
    · rintro ⟨⟨⟨hd,hp⟩,hq⟩,he⟩
      exact ⟨he,hd,by omega⟩
    · rintro ⟨he,hd,hn⟩
      exact ⟨⟨⟨hd,by omega⟩,hE q he⟩,he⟩
  have hSwap : prattLabelFirstPrefix N W=∑ q∈E,∑ p∈P,
      if q∣p-1 ∧ p≠1 then f q else 0 := by
    unfold prattLabelFirstPrefix
    rw [←Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    exact hInner p (Finset.mem_filter.mp hp).2.pos
  rw [show (fun q=>if q∈E then f q else 0)=W from rfl,hSwap]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  rw [←Finset.sum_filter]
  let A := P.filter (fun p=>q∣p-1 ∧ p≠1)
  change |∑ p∈A,f q|≤(C*(N:ℝ))*prattLabelPrimeLogWeight q
  rw [Finset.sum_const,nsmul_eq_mul,abs_mul,abs_of_nonneg (show 0≤(A.card:ℝ) from Nat.cast_nonneg _)]
  have HB : A⊆(Finset.Icc 2 N).filter (fun p=>q∣p-1) := by
    intro p hp
    obtain ⟨hP,hd,_⟩:=Finset.mem_filter.mp hp
    obtain ⟨hI,hPr⟩:=Finset.mem_filter.mp hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hPr.two_le,(Finset.mem_Icc.mp hI).2⟩,hd⟩
  have HCount : (A.card:ℝ)≤(N:ℝ)/q :=
    (Nat.cast_le.mpr (Finset.card_le_card HB)).trans (pratt_label_shift_multiples_count N q (hE q hq).pos)
  exact (mul_le_mul HCount (hf q hq) (abs_nonneg _) (by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq
      (by unfold prattLabelPrimeLogWeight; ring)

#print axioms pratt_label_first_exceptional_weight
end
end Pratt
