import Suite.MatroidV10CriticalFace

namespace MatroidBounds.Critical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E : Type} [DecidableEq E] [Fintype E]

/-- Exact normalized common maximum-price critical law via radial contact.
    No LP-duality lemma is assumed. The input is a genuine failed vector
    and deletion safety in the original independence hull. -/
theorem normalized_critical_law (valid : Finset E → Prop)
    (hEmpty : valid ∅) (hSingle : ∀ e, valid {e})
    (hErase : ∀ m e, valid m → valid (m.erase e))
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (β : ℝ) (hβ : 0 < β)
    (hFailure : (fun i => x i/β) ∉ LawHull valid)
    (hDelete : ∀ e, (fun i => if i=e then 0 else x i/β) ∈ LawHull valid) :
    ∃ (τ : ℝ) (q : E → ℝ) (p : Finset E → ℝ),
      β < τ ∧ (∀ e, 0 < x e) ∧ (∀ e, 0 < q e) ∧ Law valid p ∧
      objective q x = τ ∧ (∀ e, marginal p e = x e/τ) ∧
      (∀ m, valid m → matchingScore q m ≤ 1) ∧
      (∀ m, 0 < p m → matchingScore q m = 1) := by
  classical
  let y (i : E) := x i/β
  have hp (e : E) : 0 < x e := by
    apply lt_of_le_of_ne (hx e)
    intro h
    apply hFailure
    have he : (fun i => if i=e then 0 else x i/β) = y := by
      funext i
      by_cases hi : i=e
      · subst i; simp [y,← h]
      · simp [hi,y]
    change y ∈ LawHull valid
    rw [← he]
    exact hDelete e
  have hy (e : E) : 0 < y e := div_pos (hp e) hβ
  obtain ⟨t,ht0,ht1,hmem,hboundary⟩ := lawHull_radial_contact valid hEmpty hSingle y (fun e => (hy e).le) hFailure
  obtain ⟨w,hw,hmax⟩ := lawHull_support_objective valid hEmpty hSingle (t • y) hboundary
  have hn (e : E) : 0 ≤ w e := by
    have h := hmax _ (lawHull_erase_coord valid hErase (t • y) hmem e)
    rw [objective_erase] at h
    have hh : 0 ≤ w e * (t * y e) := by
      change objective w (t • y) - w e * (t * y e) ≤ objective w (t • y) at h
      linarith only [h]
    exact nonneg_of_mul_nonneg_left hh (mul_pos ht0 (hy e))
  have hex : ∃ e, w e ≠ 0 := by
    apply Classical.byContradiction
    intro hcase
    apply hw
    funext e
    apply Classical.byContradiction
    intro hne
    exact hcase ⟨e,hne⟩
  obtain ⟨e₀,h₀⟩ := hex
  have hwY : 0 < objective w y := Finset.sum_pos' (fun e _ => mul_nonneg (hn e) (hy e).le)
      ⟨e₀,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (hn e₀) (Ne.symm h₀)) (hy e₀)⟩
  have hwp (e : E) : 0 < w e := by
    apply lt_of_le_of_ne (hn e)
    intro hwzero
    have hd := hmax _ (hDelete e)
    change objective w (fun i => if i=e then 0 else y i) ≤ objective w (t • y) at hd
    rw [objective_erase,objective_smul,← hwzero,zero_mul,sub_zero] at hd
    have hin := mul_pos (sub_pos.mpr ht1) hwY
    nlinarith only [hd,hin]
  let M := objective w (t • y)
  have hM : 0 < M := by
    dsimp [M]
    rw [objective_smul]
    exact mul_pos ht0 hwY
  let q (i : E) := w i / M
  let τ := β/t
  have hτ : β < τ := by
    apply (lt_div_iff₀ ht0).2
    nlinarith only [mul_pos hβ (sub_pos.mpr ht1)]
  obtain ⟨p,hpLaw,hMarg⟩ := hmem
  have hScale (m : Finset E) : matchingScore q m = matchingScore w m / M := by
    unfold matchingScore
    exact (Finset.sum_div ..).symm
  have hBound (m : Finset E) (hm : valid m) : matchingScore w m ≤ M := by
    rw [← objective_indicator]
    exact hmax _ (real_indicator_mem_hull valid m hm)
  have hSupp (m : Finset E) (hm : 0 < p m) : matchingScore w m = M := by
    have hsum := mean_matchingScore w p
    have hMargFun : marginal p = t • y := funext hMarg
    rw [hMargFun] at hsum
    apply le_antisymm (hBound m (hpLaw.2.2 m hm))
    apply le_of_not_gt
    intro h
    have hb (n : Finset E) : p n * matchingScore w n ≤ p n * M := by
      by_cases hn' : 0 < p n
      · exact mul_le_mul_of_nonneg_left (hBound n (hpLaw.2.2 _ hn')) (hpLaw.1 n)
      · have hz : p n = 0 := le_antisymm (le_of_not_gt hn') (hpLaw.1 n)
        simp [hz]
    have hlt := Finset.sum_lt_sum (fun n _ => hb n)
      ⟨m,Finset.mem_univ _,mul_lt_mul_of_pos_left h hm⟩
    rw [← Finset.sum_mul,hpLaw.2.1,one_mul] at hlt
    exact (not_lt_of_ge (ge_of_eq hsum)) hlt
  have hY : x = β • y := by
    funext e
    change x e = β * (x e/β)
    field_simp [ne_of_gt hβ, ne_of_gt ht0, ne_of_gt hwY]
  have hVal : objective q x = τ := by
    have hScaleObj : objective q x = objective w x / M := by
      unfold objective
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun _ _ => div_mul_eq_mul_div ..)
    rw [hScaleObj, hY, objective_smul]
    unfold M τ
    rw [objective_smul]
    field_simp [ne_of_gt hβ, ne_of_gt ht0, ne_of_gt hwY] <;> ring
  refine ⟨τ,q,p,hτ,hp,(fun e => div_pos (hwp e) hM),hpLaw,hVal,?_,?_,?_⟩
  · intro e
    rw [hMarg]
    change t * (x e/β) = x e/(β/t)
    rw [div_div_eq_mul_div]
    ring
  · intro m hm
    rw [hScale]
    exact (div_le_iff₀ hM).2 (by simpa using hBound m hm)
  · intro m hm
    rw [hScale,hSupp m hm,div_self (ne_of_gt hM)]

#print axioms normalized_critical_law
end
end MatroidBounds.Critical
