import Suite.PrattResumeFKLSmallWeighted

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

/-- Actual finite crossing cost for long chains: recursively discard only the
at most (T+1) initial small-prime links, without discarding the weight
of the potentially unbounded first multiplier which crosses the cutoff. -/
theorem source_fixed_small_start_long_extension
    (T J : ℕ) (s X U : ℝ) (hs : 1<s) (hU : 0≤U)
    (Large : ∀ q : ℕ,q.Prime → T<q→∀ E : Finset (List ℕ),
      (∀ w∈E,J≤w.length ∧ (∀ m∈w,0<m) ∧ (w.prod:ℝ)≤X ∧
        ∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) →
      ∑ w∈E,Pratt.prattFKLChainWeight s w≤U) :
    ∀ q : ℕ,q.Prime→∀ E : Finset (List ℕ),
      (∀ w∈E,J+(T+1)≤w.length ∧ (∀ m∈w,0<m) ∧ (w.prod:ℝ)≤X ∧
        ∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) →
      ∑ w∈E,Pratt.prattFKLChainWeight s w≤ U*(1+1/(s-1))^(T+1) := by
  let K := 1+1/(s-1)
  have hK : 0<K := by
    dsimp [K]
    have H := one_div_pos.mpr (show 0<s-1 by linarith)
    linarith
  have H (n : ℕ) : ∀ q : ℕ, q.Prime → T<q+n → ∀ E : Finset (List ℕ),
      (∀ w∈E,J+n≤w.length ∧ (∀ m∈w,0<m) ∧ (w.prod:ℝ)≤X ∧
        ∀ i≤w.length,(Pratt.readPrimePath q (w.take i)).Prime) →
      ∑ w∈E,Pratt.prattFKLChainWeight s w≤ U*K^n := by
    induction n with
    | zero =>
      intro q hq hT E hE
      simpa [K] using (Large q hq (by simpa using hT) E (fun w hw=>by simpa using hE w hw))
    | succ n ih =>
      intro q hq hT E hE
      let head (w : List ℕ) := w.head?.getD 0
      let M := E.image head
      let F (m : ℕ) := E.filter (fun w=>head w=m)
      let S (m : ℕ) := (F m).image List.tail
      have hDecomp (m : ℕ) (w : List ℕ) (hw : w∈F m) : m::w.tail=w := by
        obtain ⟨hw₁,hw₂⟩:=Finset.mem_filter.mp hw
        cases w with
        | nil => have H := (hE [] hw₁).1; simp at H
        | cons a w =>
          have H : a=m := hw₂
          subst a
          rfl
      have hHead (m : ℕ) (hm : m∈M) : 0<m := by
        obtain ⟨w,hw,h⟩:=Finset.mem_image.mp hm
        have h' := hDecomp m w (Finset.mem_filter.mpr ⟨hw,h⟩)
        exact (hE w hw).2.1 m (h' ▸ List.mem_cons_self)
      have hRows (m : ℕ) (hm : m∈M) :
          (∑ w∈F m,Pratt.prattFKLChainWeight s w)≤(m:ℝ)^(-s)*(U*K^n) := by
        have hTail (u : List ℕ) (hu : u∈S m) :
            J+n≤u.length ∧ (∀ j∈u,0<j) ∧ (u.prod:ℝ)≤X ∧
              ∀ i≤u.length,(Pratt.readPrimePath (m*q+1) (u.take i)).Prime := by
          obtain ⟨w,hw,HE⟩:=Finset.mem_image.mp hu
          have HD : m::u=w := by rw [←HE]; exact hDecomp _ _ hw
          have H := hE w (Finset.mem_filter.mp hw).1
          rw [←HD] at H
          refine ⟨by simp only [List.length_cons] at H; omega,
            (fun j hj=>H.2.1 _ (List.mem_cons_of_mem _ hj)),?_,?_⟩
          · have hProd : u.prod ≤ m*u.prod := Nat.le_mul_of_pos_left _ (by linarith [hHead m hm])
            exact (Nat.cast_le.mpr hProd).trans H.2.2.1
          · exact fun i hi=>H.2.2.2 (i+1) (by simp only [List.length_cons]; omega)
        have hR : (m*q+1).Prime := by
          obtain ⟨w,hw,HE⟩:=Finset.mem_image.mp hm
          have H := hE w hw
          rw [←hDecomp m w (Finset.mem_filter.mpr ⟨hw,HE⟩)] at H
          exact H.2.2.2 1 (by simp)
        have hInc : q<m*q+1 := by
          have HQ := Nat.mul_le_mul_right q (show 1≤m by linarith [hHead m hm])
          rw [Nat.one_mul] at HQ
          omega
        have hI := ih (m*q+1) hR (by omega) (S m) hTail
        have hInj : ∀ a∈F m,∀ b∈F m,List.tail a=List.tail b→a=b := by
          intro a ha b hb H
          exact (hDecomp m a ha).symm.trans ((congrArg (List.cons m) H).trans (hDecomp m b hb))
        have hSum : (∑ w∈F m,Pratt.prattFKLChainWeight s w) =
            (m:ℝ)^(-s)*(∑ u∈S m,Pratt.prattFKLChainWeight s u) := by
          change _=(m:ℝ)^(-s)*(∑ u∈(F m).image List.tail,Pratt.prattFKLChainWeight s u)
          rw [Finset.sum_image hInj,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w hw
          conv_lhs => rw [←hDecomp m w hw]
          rfl
        rw [hSum]
        exact mul_le_mul_of_nonneg_left hI (by positivity)
      have hM₁ (m : ℕ) (hm : m∈M.erase 1) : 2≤m := by
        obtain ⟨h,mM⟩:=Finset.mem_erase.mp hm
        have hpos := hHead m mM
        omega
      have hmOrd : (∑ m∈M.erase 1,(m:ℝ)^(-s))≤1/(s-1) := by
        have H := Pratt.pratt_rankin_harmonic_finite (s-1) (by linarith) (M.erase 1) hM₁
        simpa only [show -s=-(1+(s-1)) by ring] using H
      have hMK : (∑ m∈M,(m:ℝ)^(-s))≤K := by
        by_cases h1 : 1∈M
        · have H := Finset.sum_erase_add M (fun m : ℕ=>(m:ℝ)^(-s)) h1
          simp only [Nat.cast_one,Real.one_rpow] at H
          dsimp [K]
          linarith only [H,hmOrd]
        · rw [←Finset.erase_eq_of_not_mem h1]
          exact hmOrd.trans (by dsimp [K]; linarith)
      calc
        _ = ∑ m∈M,∑ w∈F m,Pratt.prattFKLChainWeight s w := by
          rw [←Finset.sum_fiberwise_of_maps_to (show ∀ w∈E,head w∈M from fun w hw=>Finset.mem_image_of_mem _ hw)]
        _ ≤ ∑ m∈M,(m:ℝ)^(-s)*(U*K^n) := Finset.sum_le_sum hRows
        _ = (∑ m∈M,(m:ℝ)^(-s))*(U*K^n) := by rw [Finset.sum_mul]
        _ ≤ K*(U*K^n) := mul_le_mul_of_nonneg_right hMK (by positivity)
        _ = _ := by ring
  intro q hq E hE
  exact H (T+1) q hq (by omega) E hE

#print axioms source_fixed_small_start_long_extension
end
end QuantitativePratt
