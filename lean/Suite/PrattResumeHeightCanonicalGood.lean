import Suite.PrattResumeHeightSourceRounding

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

def prattCanonicalDyad (q : ℕ) : ℕ := 2^Nat.log 2 (q-1)

def prattCanonicalGood (M Q₀ : ℕ) (E : ℕ→Finset ℕ) (q : ℕ) : Prop :=
  q.Prime ∧ q≤M ∧ Q₀≤prattCanonicalDyad q ∧
    prattCanonicalDyad q<q ∧ q≤2*prattCanonicalDyad q ∧
    q-(prattCanonicalDyad q+1)∉E (prattCanonicalDyad q)

def prattRealExceptionalRoots (Y M Q₀ : ℕ) (E : ℕ→Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc Y M).filter (fun q=>q.Prime ∧ ¬prattCanonicalGood M Q₀ E q)

theorem pratt_canonical_dyad_mem (q : ℕ) (hq : 2≤q) :
    prattCanonicalDyad q<q ∧ q≤2*prattCanonicalDyad q := by
  have h := Nat.pow_log_le_self 2 (show q-1≠0 by omega)
  have h' := Nat.lt_pow_succ_log_self (by decide : 1<2) (q-1)
  rw [Nat.succ_eq_add_one,pow_succ,mul_comm] at h'
  unfold prattCanonicalDyad
  omega

theorem pratt_real_exceptional_dyad_card (E : ℕ→Finset ℕ) (Y M Q₀ i : ℕ)
    (hY : 2*Q₀≤Y) (hY4 : 4≤Y) :
    (((prattRealExceptionalRoots Y M Q₀ E).filter (fun q=>(2:ℕ)^i<q ∧ q≤(2:ℕ)^(i+1))).card)≤
      (E ((2:ℕ)^i)).card := by
  classical
  let Q := (2:ℕ)^i
  let S := (prattRealExceptionalRoots Y M Q₀ E).filter (fun q=>Q<q ∧ q≤Q*2)
  have hs : S=(prattRealExceptionalRoots Y M Q₀ E).filter
      (fun q=>(2:ℕ)^i<q ∧ q≤(2:ℕ)^(i+1)) := by simp [S,Q,pow_succ]
  rw [←hs]
  have Hsub : S.image (fun q=>q-(Q+1))⊆E Q := by
    intro n hn
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hq',hQq,hq2⟩:=Finset.mem_filter.mp hq
    obtain ⟨hr,hp,hBad⟩:=Finset.mem_filter.mp hq'
    obtain ⟨hYq,hqM⟩:=Finset.mem_Icc.mp hr
    have hi : Nat.log 2 (q-1)=i := Nat.log_eq_of_pow_le_of_lt_pow
      (show (2:ℕ)^i≤q-1 by change Q≤q-1; omega)
      (show q-1<(2:ℕ)^(i+1) by rw [pow_succ]; change q-1<Q*2; omega)
    have HD : prattCanonicalDyad q=Q := by simp [prattCanonicalDyad,Q,hi]
    by_contra hm
    apply hBad
    refine ⟨hp,hqM,?_,?_,?_,?_⟩
    · rw [HD]; omega
    · rwa [HD]
    · rw [HD]; omega
    · rwa [HD]
  have HI : Set.InjOn (fun q : ℕ=>q-(Q+1)) (S:Set ℕ) := by
    intro a ha b hb H
    have h₁ := (Finset.mem_filter.mp ha).2.1
    have h₂ := (Finset.mem_filter.mp hb).2.1
    change a-(Q+1)=b-(Q+1) at H
    omega
  have H := Finset.card_le_card Hsub
  rwa [Finset.card_image_of_injOn HI] at H

theorem pratt_real_exceptional_roots_weight (σ Y M Q₀ : ℕ) (E : ℕ→Finset ℕ)
    (C T δ : ℝ) (hY4 : 4≤Y) (hY : 2*Q₀≤Y)
    (hL : 1≤Real.log (M:ℝ)) (hC : 1≤C) (hT : 4≤T)
    (hLT : 1≤Real.log T) (hCL : C*Real.log T≤T) (hδ : 0<δ)
    (hCut : Real.exp (C*T*Real.log T)≤Y)
    (hE : ∀ Q≥Q₀, ((E Q).card:ℝ)≤6*(Q:ℝ)*Real.exp
        (-δ*Real.log (Q:ℝ)/(2*Real.log (Real.log (Q:ℝ))))) :
    ∑ p∈prattRealExceptionalRoots Y M Q₀ E,prattLogWeight σ p≤
      18*Real.log (M:ℝ)*Real.exp (-((δ/2)*C/4)*T) := by
  classical
  let EB := prattRealExceptionalRoots Y M Q₀ E
  have HB : ∀ q∈EB,Y≤q ∧ q≤M :=
    fun q hq=>Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  calc
    _ ≤ ((3:ℝ)*6)*Real.log (M:ℝ)*Real.exp (-((δ/2)*C/4)*T) := ?_
    _ = _ := by norm_num
  refine pratt_actual_dyadic_roots_mass σ Y M EB C T (δ/2) 6 hY4 hL hC hT hLT hCL
    (by positivity) (by norm_num) hCut HB ?_
  intro i _
  let Q := (2:ℕ)^i
  by_cases hQ : Q₀≤Q
  · have HC := pratt_real_exceptional_dyad_card E Y M Q₀ i hY hY4
    have H := (show (((EB.filter (fun q=>(2:ℕ)^i<q ∧ q≤(2:ℕ)^(i+1))).card):ℝ)≤
        (E Q).card by exact_mod_cast HC).trans (hE Q hQ)
    have hQR : (Q:ℝ)=(2:ℝ)^i := by exact_mod_cast (rfl : Q=(2:ℕ)^i)
    rw [hQR,Real.log_pow] at H
    convert H using 2 <;> ring
  · have HE : EB.filter (fun q=>(2:ℕ)^i<q ∧ q≤(2:ℕ)^(i+1))=∅ := by
      ext q
      simp only [Finset.mem_filter,Finset.not_mem_empty,iff_false]
      rintro ⟨hq,hlo,hhi⟩
      have hyq := (HB q hq).1
      rw [pow_succ] at hhi
      change q≤Q*2 at hhi
      omega
    rw [HE,Finset.card_empty,Nat.cast_zero]
    positivity

#print axioms pratt_real_exceptional_roots_weight
end
end Pratt
