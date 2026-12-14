import Suite.PrattResumeSparsePrimeDyadPropagation
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial

namespace Pratt
open Finset Nat
noncomputable section

/-- Keep the actual factors in (n,2n], rather than contradicting their
complete absence. This is the quantitative form of the central-binomial
argument for Bertrand's theorem. -/
theorem pratt_prime_dyad_central_binomial_actual_product (n : ℕ) (hn : 2<n) :
    n.centralBinom ≤
      ((2*n)^Nat.sqrt (2*n)*4^(2*n/3))*(∏ p∈prattSparsePrimeDyad n,p) := by
  classical
  let S := (Finset.range (2*n+1)).filter Nat.Prime
  let U := S.filter (fun p=>p≤n)
  let D := S.filter (fun p=>¬p≤n)
  let L := (Finset.range (2*n/3+1)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have n0 : 0<n := by omega
  have n20 : 0<2*n := by positivity
  have form : n.centralBinom = ∏ p∈S,f p := by
    rw [show (∏ p∈S,f p)=(∏ p∈Finset.range (2*n+1),f p) by
      apply Finset.prod_filter_of_ne
      intro p _ h
      by_contra! hP
      exact h (by simp [f,factorization_eq_zero_of_non_prime n.centralBinom hP])]
    exact n.prod_pow_factorization_centralBinom.symm
  have LU : L⊆U := by
    intro p hp
    obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hp
    have h := Finset.mem_range.mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h2⟩,by omega⟩
  have Ueq : (∏ p∈U,f p)=∏ p∈L,f p := by
    symm
    apply Finset.prod_subset LU
    intro p hp hl
    obtain ⟨hS,hn'⟩:=Finset.mem_filter.mp hp
    have P := (Finset.mem_filter.mp hS).2
    have h : 2*n<3*p := by
      have h' : ¬ p<2*n/3+1 := by
        intro hp'
        exact hl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp',P⟩)
      omega
    simp [f,factorization_centralBinom_of_two_mul_self_lt_three_mul hn hn' h]
  have UB : (∏ p∈U,f p)≤(2*n)^Nat.sqrt (2*n)*4^(2*n/3) := by
    rw [Ueq,←Finset.prod_filter_mul_prod_filter_not L (·≤Nat.sqrt (2*n))]
    apply Nat.mul_le_mul
    · let K := L.filter (fun p=>p≤Nat.sqrt (2*n))
      have H : K⊆Finset.Icc 1 (Nat.sqrt (2*n)) := by
        intro p hp
        obtain ⟨hL,hp2⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hL).2.pos,hp2⟩
      have C := Finset.card_le_card H
      rw [Nat.card_Icc,Nat.add_sub_cancel] at C
      change (∏ p∈K,f p)≤_
      calc
        _≤∏ _p∈K,2*n := Finset.prod_le_prod' (fun p _=>pow_factorization_choose_le n20)
        _=(2*n)^K.card := Finset.prod_const _
        _≤_ := pow_right_mono₀ n20 C
    · refine le_trans ?_ (primorial_le_4_pow (2*n/3))
      have Hp : (∏ p∈L.filter (fun p=>¬p≤Nat.sqrt (2*n)),f p)≤
          ∏ p∈L.filter (fun p=>¬p≤Nat.sqrt (2*n)),p := by
        apply Finset.prod_le_prod'
        intro p hp
        obtain ⟨hL,hpn⟩:=Finset.mem_filter.mp hp
        have P:Nat.Prime p := (Finset.mem_filter.mp hL).2
        have Q : n.centralBinom.factorization p≤1 :=
          Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hpn))
        exact (pow_right_mono₀ P.pos Q).trans (pow_one p).le
      exact Hp.trans (Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        (fun p hp _=>(Finset.mem_filter.mp hp).2.pos))
  have De : D=prattSparsePrimeDyad n := by
    ext p
    simp only [D,S,prattSparsePrimeDyad,Finset.mem_filter,Finset.mem_range,Finset.mem_Ioc]
    exact ⟨fun ⟨⟨h,pP⟩,q⟩=>⟨⟨by omega,by omega⟩,pP⟩,
      fun ⟨⟨q,h⟩,pP⟩=>⟨⟨by omega,pP⟩,by omega⟩⟩
  have DB : (∏ p∈D,f p)≤∏ p∈prattSparsePrimeDyad n,p := by
    rw [←De]
    apply Finset.prod_le_prod'
    intro p hp
    obtain ⟨hS,hD⟩:=Finset.mem_filter.mp hp
    have P : Nat.Prime p := (Finset.mem_filter.mp hS).2
    have Np : n<p := lt_of_not_ge hD
    have H : 2*n<p*p := by
      have Z := Nat.mul_le_mul Np.le (show 3≤p by omega)
      omega
    have Q : n.centralBinom.factorization p≤1 :=
      Nat.factorization_choose_le_one (by simpa only [pow_two] using H)
    exact (pow_right_mono₀ P.pos Q).trans (pow_one p).le
  rw [form,←Finset.prod_filter_mul_prod_filter_not S (·≤n)]
  exact Nat.mul_le_mul UB DB

#print axioms pratt_prime_dyad_central_binomial_actual_product
end
end Pratt
