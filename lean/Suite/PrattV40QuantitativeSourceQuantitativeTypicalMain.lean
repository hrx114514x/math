import Suite.PrattV40QuantitativeSourceQuantitativePrimeTypical
import Suite.PrattV40QuantitativeSourceTypicalProperPowerMass

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators
noncomputable section

def sourceTypicalCarmichaelExceptions (M : ℕ) (K γ : ℝ) : Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  let R := Real.log T
  let G := Real.exp (γ*(sourceLogStar T:ℝ))
  (Finset.Icc 1 M).filter (fun n=>K*T*R/G<(Pratt.groupCarmichaelDepth n:ℝ))

/-- The original source's simultaneous typical height and Carmichael
hitting-time scale. The same absolute log-star gain works for both. -/
theorem source_quantitative_height_and_carmichael_typical :
    ∃ γ : ℝ,0<γ ∧ ∀ D : ℝ,0<D→∃ K : ℝ,0<K ∧ ∀ᶠ M : ℕ in atTop,
      ((sourceTypicalPrimeExceptions M K γ).card:ℝ)+
      ((sourceTypicalCarmichaelExceptions M K γ).card:ℝ)≤
      (M:ℝ)*(418/(Real.log (M:ℝ))^D) := by
  obtain ⟨γ,hγ,Hheight⟩:=source_quantitative_prime_height_typical
  refine ⟨γ,hγ,?_⟩
  intro D hD
  obtain ⟨K,hK,Hheight⟩:=Hheight D hD
  refine ⟨K+3,by linarith,?_⟩
  have hT := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [Hheight,source_typical_excessive_power_top_mass γ D hγ hD,
    hT.eventually (source_logstar_gain_subpower γ 2 hγ (by norm_num)),
    hT.eventually (eventually_ge_atTop (2:ℝ))] with M Hheight Hpow hGain hBig
  simp only [Function.comp_apply] at *
  let L := Real.log (M:ℝ)
  let T := Real.log L
  let R := Real.log T
  let G := Real.exp (γ*(sourceLogStar T:ℝ))
  let S := T*R/G
  let Y := sourceTypicalPowerBase M γ
  let W := Y^2
  let J := Nat.ceil (K*S)
  let P := sourceTypicalPrimeExceptions M K γ
  let P' := sourceTypicalPrimeExceptions M (K+3) γ
  let F := sourceTypicalCarmichaelExceptions M (K+3) γ
  obtain ⟨hIni,hLogW,E,hE,hERec,hECover⟩:=Hpow
  have hT0 : 0<T := by dsimp [T,L]; linarith
  have hR0 : 0<R := Real.log_pos (by dsimp [T,L]; linarith)
  have hG0 : 0<G := Real.exp_pos _
  have hGR : G≤R := by simpa [G,R,T,L] using hGain
  have hST : T≤S := (le_div_iff₀ hG0).mpr (mul_le_mul_of_nonneg_left hGR hT0.le)
  have hS1 : 1≤S := by dsimp [T,L] at hST; linarith
  have hJ : (J:ℝ)≤K*S+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hAll : ((J+1+Nat.log 2 W:ℕ):ℝ)≤(K+3)*S := by push_cast; linarith
  have hP' : P'⊆P := by
    intro p hp
    obtain ⟨hI,hPr,hH⟩:=Finset.mem_filter.mp hp
    have hThreshold : K*S≤(K+3)*S := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    refine Finset.mem_filter.mpr ⟨hI,hPr,?_⟩
    change K*T*R/G<(Pratt.height p:ℝ)
    have H : (K+3)*T*R/G<(Pratt.height p:ℝ) := hH
    convert hThreshold.trans_lt (show (K+3)*S<(Pratt.height p:ℝ) from (by
      dsimp [S]
      convert H using 1 <;> ring)) using 1 <;> dsimp [S] <;> ring
  let Dset (p : ℕ) := (Finset.Icc 1 M).filter (fun n=>p∣n)
  have hSub : F⊆sourcePowerBadInitial W M∪(P.biUnion Dset)∪(E.biUnion Dset) := by
    intro n hn
    obtain ⟨hI,hN⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn0,hnM⟩:=Finset.mem_Icc.mp hI
    by_contra hNo
    have hDown (p : ℕ) (hp : p∈n.primeFactors) (q : ℕ)
        (hR : Relation.ReflTransGen sourcePrimeChild p q) :
        sourceNoLargeProperPower W (q-1) := by
      by_contra hBad
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hDvd := Nat.dvd_of_mem_primeFactors hp
      have hpM := (Nat.le_of_dvd hn0 hDvd).trans hnM
      have hQ : q.Prime ∧ q≤p := by
        clear hBad
        induction hR with
        | refl => exact ⟨hprime,le_rfl⟩
        | tail _ e ih => exact ⟨Pratt.child_prime e,(Pratt.child_lt e).le.trans ih.2⟩
      have hQBad : q∈sourcePowerBadParent W M := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hQ.1.two_le,hQ.2.trans hpM⟩,hQ.1,hBad⟩
      exact hNo (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p,hECover p q hprime hpM hQBad hR,Finset.mem_filter.mpr ⟨hI,hDvd⟩⟩))
    have hHt (p : ℕ) (hp : p∈n.primeFactors) : Pratt.height p≤J := by
      by_contra! hh
      have hPrime := Nat.prime_of_mem_primeFactors hp
      have hDvd := Nat.dvd_of_mem_primeFactors hp
      have hpM := (Nat.le_of_dvd hn0 hDvd).trans hnM
      have hTh : K*S<(Pratt.height p:ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hh)
      have hP : p∈P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hPrime.two_le,hpM⟩,hPrime,?_⟩
        change K*T*R/G<(Pratt.height p:ℝ)
        convert hTh using 1 <;> dsimp [S] <;> ring
      exact hNo (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hP,Finset.mem_filter.mpr ⟨hI,hDvd⟩⟩)))
    have hW : sourceNoLargeProperPower W n := by
      by_contra hBad
      exact hNo (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI,hBad⟩)))
    have HDepth := source_carmichael_integer_depth_clean W J n hn0 hW hHt hDown
    have hH : (Pratt.groupCarmichaelDepth n:ℝ)≤(K+3)*S :=
      (Nat.cast_le.mpr HDepth).trans hAll
    have hBad : (K+3)*S<(Pratt.groupCarmichaelDepth n:ℝ) := by
      change (K+3)*T*R/G<(Pratt.groupCarmichaelDepth n:ℝ) at hN
      convert hN using 1 <;> dsimp [S] <;> ring
    exact (not_lt_of_ge hH) hBad
  have hMuls (Z : Finset ℕ) (hZ : ∀ p∈Z,0<p) :
      ((Z.biUnion Dset).card:ℝ)≤(M:ℝ)*(∑ p∈Z,1/(p:ℝ)) := by
    rw [Finset.mul_sum]
    exact (Nat.cast_le.mpr Finset.card_biUnion_le).trans (by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum (fun p hp=>(Pratt.pratt_card_positive_multiples_le M p (hZ p hp)).trans_eq
        (div_eq_mul_one_div _ _)))
  have Hsub := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  have Hsub' := Finset.card_union_le (sourcePowerBadInitial W M) (P.biUnion Dset)
  have hCard : (F.card:ℝ)≤((sourcePowerBadInitial W M).card:ℝ)+
      ((P.biUnion Dset).card:ℝ)+((E.biUnion Dset).card:ℝ) := by
    exact_mod_cast Hsub.trans (Nat.add_le_add_right Hsub' _)
  have hPC := hMuls P (fun p hp=>(Finset.mem_filter.mp hp).2.1.pos)
  have hEC := hMuls E (fun p hp=>(by have h := (hE p hp).1; omega : 0<p))
  have hOne := hCard.trans (add_le_add (add_le_add hIni (hPC.trans
    (mul_le_mul_of_nonneg_left Hheight.2 (Nat.cast_nonneg _)))) (hEC.trans
    (mul_le_mul_of_nonneg_left hERec (Nat.cast_nonneg _))))
  have hPCard : (P'.card:ℝ)≤(M:ℝ)*(99/L^D) :=
    (Nat.cast_le.mpr (Finset.card_le_card hP')).trans Hheight.1
  exact (add_le_add hPCard hOne).trans_eq (by ring)

#print axioms source_quantitative_height_and_carmichael_typical
end
end QuantitativePratt
