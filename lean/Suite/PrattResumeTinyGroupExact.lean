import Suite.PrattResumeTinyStopped
import Suite.PrattResumeTinyFirstFrontier

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000

def prattTinyWeight (τ : ℝ) (q : ℕ) (w : List ℕ) : ℝ :=
  τ^w.length*(q:ℝ)/(readPrimePath q w:ℝ)

private theorem pratt_tiny_weight_append (τ : ℝ) (q : ℕ) (u v : List ℕ)
    (hp : 0<readPrimePath q u) :
    prattTinyWeight τ q (u++v)=prattTinyWeight τ q u*prattTinyWeight τ (readPrimePath q u) v := by
  unfold prattTinyWeight
  rw [readPrimePath_append,List.length_append,pow_add]
  have H : (readPrimePath q u:ℝ)≠0 := by exact_mod_cast hp.ne'
  by_cases Hr : (readPrimePath (readPrimePath q u) v:ℝ)=0
  · simp [Hr]
  · field_simp [H,Hr]
    ring

/-- Exact finite first-frontier cluster bound for actual prime words.
    The only mass input is the uniform tail continuation cutoff; route
    uniqueness identifies the same prefix for every member of a group. -/
theorem pratt_tiny_exact_cluster_bound (Q q h : ℕ) (b η : ℝ)
    (S : Finset (List ℕ)) (g : Option ℕ)
    (hq : q.Prime) (hu : 1≤Real.log (q:ℝ)) (hη : 0≤η) (hη' : η≤1/16)
    (hStop : ∀ w∈S,prattTinyStopped b q h w)
    (hWin : ∀ w∈S,∀ i ≤ w.length,Q<readPrimePath q (w.take i) ∧
      readPrimePath q (w.take i)≤Q*Q ∧ (readPrimePath q (w.take i)).Prime)
    (hCont : ∀ r : ℕ,
      (∑ z∈((S.filter (fun w=>prattTinyWordFirst (prattTinyMark q) q w=some r)).image
        (fun w=>w.drop (w.length-h))),prattTinyWeight ((2:ℝ)^η) r z)≤(Real.log (q:ℝ))^(1/16:ℝ)) :
    ∑ w∈S.filter (fun w=>prattTinyWordFirst (prattTinyMark q) q w=g),
      prattTinyWeight ((2:ℝ)^η) q w ≤ (Real.log (q:ℝ))^(-3:ℝ) := by
  classical
  let first (w : List ℕ) := w.take (w.length-h)
  let last (w : List ℕ) := w.drop (w.length-h)
  let u := Real.log (q:ℝ)
  let τ := (2:ℝ)^η
  let X := S.filter (fun w=>prattTinyWordFirst (prattTinyMark q) q w=g)
  have hτ : 0<τ := by unfold τ; positivity
  change (∑ w∈X,prattTinyWeight τ q w)≤u^(-3:ℝ)
  by_cases hX : X.Nonempty
  · obtain ⟨w₀,hw₀⟩:=hX
    obtain ⟨hw₀S,hw₀g⟩:=Finset.mem_filter.mp hw₀
    let r := readPrimePath q (first w₀)
    have hR : g=some r := hw₀g.symm.trans (pratt_tiny_stopped_frontier_exact b q h w₀ (hStop w₀ hw₀S))
    have hr (w : List ℕ) (hw : w∈X) : readPrimePath q (first w)=r := by
      obtain ⟨hwS,hwg⟩:=Finset.mem_filter.mp hw
      exact Option.some.inj ((pratt_tiny_stopped_frontier_exact b q h w (hStop w hwS)).symm.trans
        (hwg.trans hR))
    have hRoute (w : List ℕ) (hw : w∈S) :
        LabelledRoute (lowWindowPrimeLink Q) q (readPrimePath q (first w)) (primePathTrace q (first w)) := by
      apply primePath_word_actual_route
      · intro i hi
        have hi' : i≤w.length-h := by unfold first at hi; rw [List.length_take] at hi; omega
        unfold first
        rw [List.take_take,Nat.min_eq_left hi']
        exact hWin w hw _ (hi'.trans (Nat.sub_le _ _))
      · exact fun m hm=>((by decide : 0<2).trans_le
          (pratt_tiny_word_multipliers b q w (hStop w hw).1 _ (List.mem_of_mem_take hm)))
    have hPr (w : List ℕ) (hw : w∈X) : first w=first w₀ :=
      pratt_actual_prime_words_endpoint_injective Q q _ _ hq.pos
        (hRoute w (Finset.mem_filter.mp hw).1) (hRoute w₀ hw₀S) (hr _ hw)
    have hRp : 0<r := by
      change 0<readPrimePath q (w₀.take (w₀.length-h))
      exact (hWin w₀ hw₀S _ (Nat.sub_le _ _)).2.2.pos
    have hLast : ∀ x∈X,∀ y∈X,last x=last y→x=y := by
      intro x hx y hy E
      have Hx : first x++last x=x := List.take_append_drop _ _
      have Hy : first y++last y=y := List.take_append_drop _ _
      rw [←Hx,←Hy,hPr x hx,hPr y hy,E]
    have hEq (w : List ℕ) (hw : w∈X) :
        prattTinyWeight τ q w=prattTinyWeight τ q (first w₀)*prattTinyWeight τ r (last w) := by
      have E : first w++last w=w := List.take_append_drop _ _
      have Hp : 0<readPrimePath q (first w) := (hr w hw).symm ▸ hRp
      conv_lhs => rw [←E]
      rw [pratt_tiny_weight_append _ _ _ _ Hp,hr w hw,hPr w hw]
    have hCont' : ∑ z∈X.image last,prattTinyWeight τ r z≤u^(1/16:ℝ) := by
      unfold X last
      rw [hR]
      exact hCont r
    have HP : 0≤prattTinyWeight τ q (first w₀) := by unfold prattTinyWeight; positivity
    have hMass : (∑ w∈X,prattTinyWeight τ q w)≤prattTinyWeight τ q (first w₀)*u^(1/16:ℝ) := by
      rw [Finset.sum_congr rfl hEq,←Finset.mul_sum,← Finset.sum_image hLast]
      exact mul_le_mul_of_nonneg_left hCont' HP
    have hD : (2:ℝ)^(first w₀).length≤(r:ℝ)/(q:ℝ) := by
      apply (le_div_iff₀ (by exact_mod_cast hq.pos)).mpr
      exact_mod_cast primePath_doubling (first w₀) q
        (fun m hm=>pratt_tiny_word_multipliers b q w₀ (hStop w₀ hw₀S).1 _ (List.mem_of_mem_take hm))
    have hReach : u^4≤(r:ℝ)/(q:ℝ) := (hStop w₀ hw₀S).2.2.2.1
    have hW : prattTinyWeight τ q (first w₀)≤τ^(first w₀).length/((r:ℝ)/(q:ℝ)) := by
      unfold prattTinyWeight
      change τ^(first w₀).length*(q:ℝ)/(r:ℝ)≤_
      have hr' : (r:ℝ)≠0 := by exact_mod_cast hRp.ne'
      have hq' : (q:ℝ)≠0 := by exact_mod_cast hq.ne_zero
      exact le_of_eq (by field_simp [hr',hq'])
    exact hMass.trans (pratt_first_frontier_group_weight u η ((r:ℝ)/(q:ℝ))
      (prattTinyWeight τ q (first w₀)) (u^(1/16:ℝ)) (first w₀).length hu hη hη'
      hD hReach HP (by positivity) hW le_rfl)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX,Finset.sum_empty]
    have hUP : 0<u := by unfold u; linarith
    exact (Real.rpow_pos_of_pos hUP _).le

#print axioms pratt_tiny_exact_cluster_bound
end
end Pratt
