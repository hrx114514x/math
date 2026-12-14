import Suite.PrattResumeTinyContinuationCutoff

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_prime_prefix_words_mem (M : Finset ℕ) (q : ℕ) (w : List ℕ)
    (hM : ∀ m∈w,m∈M) (hPrime : ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) :
    w∈prattPathWordSet M Nat.Prime w.length q := by
  apply (pratt_path_word_mem_exact _ _ _ _ _).mpr
  refine ⟨rfl,?_⟩
  induction w generalizing q with
  | nil => trivial
  | cons m w ih =>
    exact ⟨hM m (by simp),hPrime 1 (by simp),
      ih _ (fun t ht=>hM t (List.mem_cons_of_mem _ ht))
        (fun i hi=>hPrime (i+1) (by simp only [List.length_cons]; omega))⟩

/-- The source's actual first-frontier group bound u⁻³, with the
    continuation mass supplied by the verified prime TV rather than an
    assumed abstract branching process. -/
theorem pratt_tiny_group_mass_from_actual_TV (Q q h : ℕ) (b η C : ℝ)
    (I : Finset ℕ) (N : ℕ) (S : Finset (List ℕ)) (g : Option ℕ)
    (hq : q.Prime) (hu : 1≤Real.log (q:ℝ)) (hη : 0≤η) (hη' : η≤1/16)
    (hC : 2≤C) (hC₀ : prattTVConstant 1≤C) (hI : ∀ i∈I,i ≤ N)
    (hCut : 2*C^h*(prattScale N/prattScale 0)^(1/4:ℝ)≤(Real.log (q:ℝ))^(1/16:ℝ))
    (hStop : ∀ w∈S,prattTinyStopped b q h w)
    (hMult : ∀ w∈S,∀ m∈w,m∈I.biUnion prattMultiplierIndex)
    (hWin : ∀ w∈S,∀ i ≤ w.length,Q<readPrimePath q (w.take i) ∧
      readPrimePath q (w.take i)≤Q*Q ∧ (readPrimePath q (w.take i)).Prime) :
    ∑ w∈S.filter (fun w=>prattTinyWordFirst (prattTinyMark q) q w=g),
      prattTinyWeight ((2:ℝ)^η) q w ≤ (Real.log (q:ℝ))^(-3:ℝ) := by
  classical
  apply pratt_tiny_exact_cluster_bound Q q h b η S g hq hu hη hη' hStop hWin
  intro r
  let V := ((S.filter (fun w=>prattTinyWordFirst (prattTinyMark q) q w=some r)).image
    (fun w=>w.drop (w.length-h)))
  let τ := (2:ℝ)^η
  change (∑ z∈V,prattTinyWeight τ r z)≤_
  by_cases hV : V.Nonempty
  · have actual (v : List ℕ) (hv : v∈V) :
        r.Prime ∧ v.length=h ∧
        v∈prattPathWordSet (I.biUnion prattMultiplierIndex) Nat.Prime h r ∧
        (∀ m∈v,2≤m) := by
      obtain ⟨w,hw,HE⟩:=Finset.mem_image.mp hv
      obtain ⟨hwS,hwg⟩:=Finset.mem_filter.mp hw
      let j := w.length-h
      let p := w.take j
      have hs := hStop w hwS
      have HR : readPrimePath q p=r :=
        Option.some.inj ((pratt_tiny_stopped_frontier_exact b q h w hs).symm.trans hwg)
      have hR : r.Prime := HR ▸ (hWin w hwS j (Nat.sub_le _ _)).2.2
      have HV : p++v=w := by rw [←HE]; exact List.take_append_drop _ _
      have hp : p.length=j := by unfold p; rw [List.length_take,Nat.min_eq_left (Nat.sub_le _ _)]
      have hLen : v.length=h := by
        rw [←HE,List.length_drop]
        have H := hs.2.2.1
        omega
      have hPrime (i : ℕ) (hi : i ≤ v.length) : (readPrimePath r (v.take i)).Prime := by
        have H := congrArg List.length HV
        rw [List.length_append,hp] at H
        have HF := (hWin w hwS (j+i) (by omega)).2.2
        have HW : w.take (j+i)=p++v.take i := by
          have HT : p.take (j+i)=p := List.take_of_length_le (by omega)
          rw [←HV,List.take_append_eq_append_take,HT,hp,Nat.add_sub_cancel_left]
        rwa [HW,readPrimePath_append,HR] at HF
      have HIn (m : ℕ) (hm : m∈v) : m∈w := by rw [←HV]; exact List.mem_append_right _ hm
      have Hmem := pratt_prime_prefix_words_mem (I.biUnion prattMultiplierIndex) r v
        (fun m hm=>hMult w hwS m (HIn m hm)) hPrime
      rw [hLen] at Hmem
      exact ⟨hR,hLen,Hmem,fun m hm=>pratt_tiny_word_multipliers b q w hs.1 m (HIn m hm)⟩
    obtain ⟨v,hv⟩:=hV
    have hR := (actual v hv).1
    have hτ : 0≤τ := by positivity
    have hτ₂ : τ≤2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ)≤2) (show η≤1 by linarith)
    have HH := pratt_prime_tiny_continuations_total I {h} N h r τ C (fun _=>V) hI
      (fun j hj=>le_of_eq (Finset.mem_singleton.mp hj)) hR hτ hτ₂ hC hC₀
      (fun j hj v hv=>by have H:=Finset.mem_singleton.mp hj; subst j; exact (actual v hv).2.2.1)
      (fun _ _ v hv=>(actual v hv).2.2.2)
    rw [Finset.sum_singleton] at HH
    exact HH.trans hCut
  · rw [Finset.not_nonempty_iff_eq_empty.mp hV,Finset.sum_empty]
    positivity

#print axioms pratt_tiny_group_mass_from_actual_TV
end
end Pratt
