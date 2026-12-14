import Suite.RankV10ExteriorCoordinateDimension
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2400000
/-- Sum a symmetric off-diagonal array exactly by taking twice its
upper-half sum. This controls the normalization in wedge reconstruction. -/
theorem sum_symmetric_offset_pairs_eq_twice_upper
    {K : Type*} [Fintype K] [LinearOrder K] (A : K×K → ℂ)
    (hSwap : ∀ p, A p.swap=A p) (hDiag : ∀ i, A (i,i)=0) :
    (∑ p : K×K,A p)=2*(∑ p : UpperPair K,A p.1) := by
  classical
  let H (p : K×K) : ℂ := if p.1<p.2 then A p else 0
  let R (p : K×K) : ℂ := if p.2<p.1 then A p else 0
  have hHR (p : K×K) : A p=H p+R p := by
    rcases p with ⟨i,j⟩
    rcases lt_trichotomy i j with h|rfl|h
    · simp [H,R,h,not_lt_of_gt h]
    · simp [H,R,hDiag]
    · simp [H,R,h,not_lt_of_gt h]
  have he : (∑ p,R p)=∑ p,H p := by
    calc
      _ = ∑ p : K×K,R ((Equiv.prodComm K K) p) := (Equiv.sum_comp (Equiv.prodComm K K) R).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        simp [R,H,hSwap]
  have hs : (∑ p : K×K,H p)=∑ p : UpperPair K,A p.1 := by
    rw [show (∑ p : K×K,H p)=∑ p ∈ Finset.univ.filter (fun p : K×K => p.1<p.2), A p by
      rw [Finset.sum_filter]]
    exact Finset.sum_subtype _ (by simp) A
  calc
    _ = ∑ p : K×K,(H p+R p) := Finset.sum_congr rfl (fun p _ => hHR p)
    _ = _ := by rw [Finset.sum_add_distrib,he,hs,two_mul]
#print axioms sum_symmetric_offset_pairs_eq_twice_upper
/-- Expand a wedge of two actual basis-coordinate combinations into
unordered basis wedges with their exact 2×2 coefficient determinants. -/
theorem actual_wedge_of_basis_combinations_upper_sum
    {K I : Type*} [Fintype K] [LinearOrder K] (w : K → I → ℂ) (a b : K → ℂ) :
    coordinateWedge (∑ i,a i • w i) (∑ j,b j • w j)=
      ∑ p : UpperPair K, (a p.1.1*b p.1.2-a p.1.2*b p.1.1) • coordinateWedge (w p.1.1) (w p.1.2) := by
  classical
  funext uv
  let H (p : K×K) := a p.1*b p.2*coordinateWedge (w p.1) (w p.2) uv
  let F (p : K×K) := (a p.1*b p.2-a p.2*b p.1)*coordinateWedge (w p.1) (w p.2) uv
  have hF (p : K×K) : F p=H p+H p.swap := by simp [F,H,coordinateWedge]; ring
  have hs : (∑ p : K×K,F p)=2*(∑ p : K×K,H p) := by
    calc
      _ = ∑ p : K×K,(H p+H ((Equiv.prodComm K K) p)) :=
        Finset.sum_congr rfl fun p _ => hF p
      _ = _ := by rw [Finset.sum_add_distrib,Equiv.sum_comp (Equiv.prodComm K K) H,two_mul]
  have ht := sum_symmetric_offset_pairs_eq_twice_upper F
    (fun p => by simp [F,coordinateWedge]; ring) (fun i => by simp [F])
  have he : (∑ p : K×K,H p)=∑ p : UpperPair K,F p.1 :=
    mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) (hs.symm.trans ht)
  have hW : coordinateWedge (∑ i,a i • w i) (∑ j,b j • w j) uv=∑ p : K×K,H p := by
    rw [Fintype.sum_prod_type]
    simp only [coordinateWedge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,H]
    rw [mul_comm (∑ i,b i*w i uv.1) (∑ j,a j*w j uv.2)]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,F] using hW.trans he
#print axioms actual_wedge_of_basis_combinations_upper_sum
end PPTRank
