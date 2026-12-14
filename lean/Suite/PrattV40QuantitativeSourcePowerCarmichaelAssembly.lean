import Suite.PrattV40QuantitativeSourceCarmichaelActualRecipients
import Suite.PrattResumeCarmichaelExceptionalCount

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceTallPrimeSet (X J : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter (fun p=>p.Prime ∧ J<Pratt.height p)

def sourceCarmichaelDepthExceptional (W J X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n=>J+1+Nat.log 2 W<Pratt.groupCarmichaelDepth n)

theorem source_power_carmichael_exception_assembly (Y J X : ℕ) (hY : 2≤Y) :
    ((sourceCarmichaelDepthExceptional (Y^2) J X).card:ℝ) ≤
      (X:ℝ)*((1/((Y:ℝ)-1)+1/(Y:ℝ))+
        (∑ p∈sourceTallPrimeSet X J,1/(p:ℝ))+
        (∑ p∈sourceExcessivePowerTop (Y^2) X,1/(p:ℝ))) := by
  let W := Y^2
  let Tall := sourceTallPrimeSet X J
  let Top := sourceExcessivePowerTop W X
  let D (p : ℕ) := (Finset.Icc 1 X).filter (fun n=>p∣n)
  have hSubset : sourceCarmichaelDepthExceptional W J X ⊆
      sourcePowerBadInitial W X ∪ (Tall.biUnion D) ∪ (Top.biUnion D) := by
    intro n hn
    obtain ⟨hI,hD⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn0,hnX⟩:=Finset.mem_Icc.mp hI
    by_contra hNo
    have hW : sourceNoLargeProperPower W n := by
      by_contra hN
      exact hNo (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI,hN⟩)))
    have hHeight (p : ℕ) (hp : p∈n.primeFactors) : Pratt.height p≤J := by
      by_contra! hpH
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpD := Nat.dvd_of_mem_primeFactors hp
      have hpX := (Nat.le_of_dvd hn0 hpD).trans hnX
      have hpT : p∈Tall := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le,hpX⟩,hprime,hpH⟩
      exact hNo (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p,hpT,Finset.mem_filter.mpr ⟨hI,hpD⟩⟩)))
    have hReach (p : ℕ) (hp : p∈n.primeFactors) (q : ℕ)
        (hR : Relation.ReflTransGen sourcePrimeChild p q) :
        sourceNoLargeProperPower W (q-1) := by
      by_contra hN
      have hP := Nat.prime_of_mem_primeFactors hp
      have hPD := Nat.dvd_of_mem_primeFactors hp
      have hpX := (Nat.le_of_dvd hn0 hPD).trans hnX
      have qInfo : q.Prime ∧ q≤p := by
        clear hN
        induction hR with
        | refl => exact ⟨hP,le_rfl⟩
        | tail _ e ih => exact ⟨Pratt.child_prime e, (Pratt.child_lt e).le.trans ih.2⟩
      have hq2 : 2<q := by
        have hq := qInfo.1.two_le
        by_contra hM
        have hqE : q=2 := by omega
        subst q
        simp [sourceNoLargeProperPower] at hN
      have hqRoot : q∈sourcePowerBadParent W X :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq2.le,qInfo.2.trans hpX⟩,qInfo.1,hN⟩
      have ht : p∈Top := Finset.mem_biUnion.mpr ⟨q,hqRoot,
        source_actual_pratt_descendant_recipient X p q hP hpX hq2 hR⟩
      exact hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,ht,Finset.mem_filter.mpr ⟨hI,hPD⟩⟩))
    exact (not_lt_of_ge (source_carmichael_integer_depth_clean W J n hn0 hW hHeight hReach)) hD
  have hD₀ (S : Finset ℕ) (hP : ∀ p∈S,0<p) :
      ((S.biUnion D).card:ℝ) ≤ (X:ℝ)*(∑ p∈S,1/(p:ℝ)) := by
    rw [Finset.mul_sum]
    exact (Nat.cast_le.mpr Finset.card_biUnion_le).trans (by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum (fun p hp=>(Pratt.pratt_card_positive_multiples_le X p (hP p hp)).trans_eq
        (div_eq_mul_one_div _ _)))
  have hTall (p : ℕ) (hp : p∈Tall) : 0<p :=
    (Finset.mem_filter.mp hp).2.1.pos
  have hTop (p : ℕ) (hp : p∈Top) : 0<p := by
    obtain ⟨q,hq,hp⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hp
    have H := (Finset.mem_filter.mp hw).2.2.1 w.length le_rfl
    rw [List.take_length] at H
    exact H.pos
  have hCount : ((sourceCarmichaelDepthExceptional W J X).card:ℝ) ≤
      ((sourcePowerBadInitial W X).card:ℝ)+((Tall.biUnion D).card:ℝ)+((Top.biUnion D).card:ℝ) := by
    have H₁ := (Finset.card_le_card hSubset).trans (Finset.card_union_le _ _)
    have H₂ := Finset.card_union_le (sourcePowerBadInitial W X) (Tall.biUnion D)
    exact_mod_cast H₁.trans (Nat.add_le_add_right H₂ _)
  dsimp [W] at *
  calc
    _ ≤ _ := hCount
    _ ≤ (X:ℝ)*(1/((Y:ℝ)-1)+1/(Y:ℝ)) +
      (X:ℝ)*(∑ p∈Tall,1/(p:ℝ))+(X:ℝ)*(∑ p∈Top,1/(p:ℝ)) :=
      add_le_add (add_le_add (source_excessive_power_initial_mass Y X hY) (hD₀ Tall hTall)) (hD₀ Top hTop)
    _ = _ := by dsimp [Top,Tall]; ring

#print axioms source_power_carmichael_exception_assembly
end
end QuantitativePratt
