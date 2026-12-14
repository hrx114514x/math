import Suite.PrattResumeTinyEarlyAssembly
import Suite.PrattResumeTinyOvershoot

namespace Pratt
noncomputable section
set_option maxHeartbeats 1450000

def prattTinyBefore (b : ℝ) (q : ℕ) (w : List ℕ) : Prop :=
  prattTinyWord b q w ∧ ∀ i ≤ w.length,
    (readPrimePath q (w.take i):ℝ)/(q:ℝ)<(Real.log (q:ℝ))^4

def prattTinyAfterEarly (b : ℝ) (q h : ℕ) (w : List ℕ) : Prop :=
  ∃ j < h,prattTinyStopped b q j w

/-- Early words that have reached the first frontier have a true
    factorization into their first prefix and fewer than h remaining
    tiny links. The first prefix lies in the FKL ratio window. -/
theorem pratt_tiny_early_after_prefix (Q q h : ℕ) (b : ℝ)
    (hq : 1 < q) (hb : 0≤b)
    (hu : (2:ℝ)^b+1≤Real.log (q:ℝ)) (hQ : 0<(Q:ℝ)) (hQq : Q≤q)
    (w : List ℕ) (hW : prattTinyAfterEarly b q h w)
    (hWin : ∀ i ≤ w.length,readPrimePath q (w.take i)≤Q*Q)
    (hPrime : ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) :
    ∃ u v : List ℕ,u++v=w ∧ v.length < h ∧
      (∀ m∈u,2≤m) ∧ (∀ n ≤ u.length,(readPrimePath q (u.take n)).Prime) ∧
      (readPrimePath q u:ℝ)/(q:ℝ)≤(Real.log (q:ℝ))^(b+5) := by
  obtain ⟨j,hj,hs⟩:=hW
  let f := w.length-j
  let u := w.take f
  let v := w.drop f
  have hf : 0 < f := hs.2.1
  have hfL : f≤w.length := Nat.sub_le _ _
  have hLen : u.length=f := by unfold u; rw [List.length_take,Nat.min_eq_left hfL]
  have hf₀ : f-1 < w.length := lt_of_lt_of_le (by omega) hfL
  let p := readPrimePath q (w.take (f-1))
  let m := w[f-1]
  have hM : (m:ℝ)≤(Real.log (p:ℝ))^b :=
    pratt_tiny_actual_multiplier_nth b q w hs.1 (f-1) hf₀
  have hP : 1 < p := (hPrime (f-1) hf₀.le).one_lt
  have hpLog : Real.log (p:ℝ)≤2*Real.log (q:ℝ) := by
    have H := Real.log_le_log (show 0<(p:ℝ) by exact_mod_cast (show 0 < p by omega))
      (show (p:ℝ)≤(Q:ℝ)*(Q:ℝ) by exact_mod_cast hWin (f-1) hf₀.le)
    rw [Real.log_mul hQ.ne' hQ.ne'] at H
    have H' := Real.log_le_log hQ (show (Q:ℝ)≤q by exact_mod_cast hQq)
    linarith only [H,H']
  have hPrev : (p:ℝ)/(q:ℝ)<(Real.log (q:ℝ))^4 := hs.2.2.2.2 (f-1) (by omega)
  have hEq : w.take (f-1)++[m]=u := by
    have H := List.take_append_getElem (l:=w) hf₀
    change w.take (f-1)++[m]=w.take (f-1+1) at H
    unfold u
    rwa [show f-1+1=f by omega] at H
  have hEnd : readPrimePath q u=m*p+1 := by
    rw [←hEq,readPrimePath_append]
    rfl
  refine ⟨u,v,List.take_append_drop _ _,?_,?_,?_,?_⟩
  · unfold v f
    rw [List.length_drop]
    have H := hs.2.2.1
    omega
  · intro m hm
    exact pratt_tiny_word_multipliers b q w hs.1 m (List.mem_of_mem_take hm)
  · intro n hn
    rw [hLen] at hn
    unfold u
    rw [List.take_take,Nat.min_eq_left hn]
    exact hPrime n (hn.trans hfL)
  · rw [hEnd]
    exact pratt_tiny_first_frontier_overshoot q p m b hq.le hP hb hu hPrev hpLog hM

#print axioms pratt_tiny_early_after_prefix
end
end Pratt
