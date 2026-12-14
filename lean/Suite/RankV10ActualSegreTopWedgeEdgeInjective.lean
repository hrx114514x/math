import Suite.RankV10ActualLaurentGridValidity
import Suite.RankV10ActualTotalKoszulWedgeChase
import Suite.RankV10ActualProductCechKoszulDegree
namespace PPTRank
open scoped BigOperators

/-- The polynomial Laurent ring and finite coefficient presentations
give literally the same vertical map. -/
theorem productCechLaurentDifferential_ring_eq
    {I J R : Type*} [LinearOrder I] [LinearOrder J] [CommRing R]
    (c : ProjectiveProductLaurentCochain I J R) (s : Finset I) (t : Finset J) :
    productCechLaurentDifferential c s t=
      (productCechDifferential (R:=SegreLaurentRing I J R) c s t) := by
  have H (n : ℕ) (x : SegreLaurentRing I J R) :
      ((-1:R)^n) • x=(-1:SegreLaurentRing I J R)^n*x := by
    rw [Algebra.smul_def,map_pow,map_neg,map_one]
  unfold productCechLaurentDifferential productCechDifferential cechIncidenceDifferential
  simp_rw [H]

/-- Actual upper-right edge injection of the Segre Čech–Koszul grid.
No total boundary in a twist t<b can be supported solely in the last
Koszul wedge column, unless the boundary is zero. -/
theorem actual_segre_laurent_top_wedge_edge_no_nonzero_boundary
    {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K]
    [LinearOrder I] [LinearOrder J] [LinearOrder K] [CommRing R]
    (t : ℕ) (ht : t<Fintype.card J)
    (hD : Fintype.card K=Fintype.card I+Fintype.card J-2)
    (w : K→SegreLaurentRing I J R)
    (hw : ∀ i,∀ a∈(w i).support,
      (∀ j,0≤a.1 j) ∧ (∀ j,0≤a.2 j) ∧ (∑ j,a.1 j)=1 ∧ (∑ j,a.2 j)=1)
    (b f : SegreLaurentTotalGrid I J K R)
    (hb : ValidSegreLaurentTotalGrid (t:ℤ) (-1) b)
    (hf : ∀ k s u,k.card<Fintype.card K→f k s u=0)
    (hEq : segreCechKoszulTotalDifferential w b=f) :
    f=0 := by
  classical
  let d := Fintype.card K
  have remove (p : ℕ) (hp : p<d) (c : SegreLaurentTotalGrid I J K R)
      (hc : ValidSegreLaurentTotalGrid (t:ℤ) (-1) c)
      (hcP : vanishesBelowKoszulWedge p c)
      (hcf : segreCechKoszulTotalDifferential w c=f) :
      ∃ c' : SegreLaurentTotalGrid I J K R,
        ValidSegreLaurentTotalGrid (t:ℤ) (-1) c' ∧
        vanishesBelowKoszulWedge (p+1) c' ∧
        segreCechKoszulTotalDifferential w c'=f := by
    let j := d-p
    have hj : 0<j := by dsimp [j]; omega
    have hJD : j≤Fintype.card I+Fintype.card J-2 := by dsimp [j,d]; omega
    have hdp : p+j=d := by dsimp [j]; omega
    have prim (k : Finset K) (hk : k.card=p) :
        ∃ e : ProjectiveProductLaurentCochain I J R,
          (∀ s u a,¬productCechMonomialAllowed (cechLaurentNegativeSupport a.1)
            (cechLaurentNegativeSupport a.2) s u→e s u a=0) ∧
          (∀ s u,s.card+u.card≠(j-1)+1→e s u=0) ∧
          (productCechLaurentActive e⊆productCechLaurentActive (c k)) ∧
          ∀ s u,productCechLaurentDifferential e s u=c k s u := by
      apply actual_segre_koszul_laurent_column_no_incoming_cohomology t j hj hJD ht
      · intro s u a ha
        apply Finsupp.not_mem_support_iff.mp
        intro ha'
        exact ha ((hc.cell k s u a ha').1)
      · intro s u h
        apply hc.grade
        have hdZ : (p:ℤ)+j=d := by exact_mod_cast hdp
        rw [hk]
        omega
      · intro a ha
        obtain ⟨⟨s,u⟩,_,hA⟩ := Finset.mem_biUnion.mp ha
        have H := (hc.cell k s u a hA).2
        have hdZ : (p:ℤ)+j=d := by exact_mod_cast hdp
        rw [hk] at H
        exact ⟨by omega,by omega⟩
      · intro s u
        have H := congrFun (congrFun (congrFun hcf k) s) u
        rw [hf k s u (by omega)] at H
        change segreKoszulVertical c k s u+(-1:SegreLaurentRing I J R)^(s.card+u.card)*
          segreKoszulHorizontal w c k s u=0 at H
        rw [segre_koszul_horizontal_vanishes_on_or_below_first_column w c p hcP k s u (by omega),mul_zero,add_zero] at H
        rw [productCechLaurentDifferential_ring_eq]
        exact H
    let a : SegreLaurentTotalGrid I J K R :=
      fun k => if hk : k.card=p then Classical.choose (prim k hk) else 0
    have ha0 (k : Finset K) (hk : k.card≠p) (s : Finset I) (u : Finset J) : a k s u=0 := by simp [a,hk]
    have haP : vanishesBelowKoszulWedge p a := fun k s u h => ha0 k (ne_of_lt h) s u
    have haGrid : ValidSegreLaurentTotalGrid (t:ℤ) (-2) a := by
      constructor
      · intro k s u a' ha'
        by_cases hk : k.card=p
        · have H := Classical.choose_spec (prim k hk)
          have haEq : a k=Classical.choose (prim k hk) := dif_pos hk
          rw [haEq] at ha'
          have hAllowed : productCechMonomialAllowed (cechLaurentNegativeSupport a'.1)
                (cechLaurentNegativeSupport a'.2) s u := by
            by_contra hn
            exact Finsupp.mem_support_iff.mp ha' (H.1 s u a' hn)
          have hSupport : a'∈productCechLaurentActive (c k) :=
            H.2.2.1 (Finset.mem_biUnion.mpr ⟨(s,u),Finset.mem_univ _,ha'⟩)
          obtain ⟨⟨s₀,u₀⟩,_,h₀⟩ := Finset.mem_biUnion.mp hSupport
          exact ⟨hAllowed,(hc.cell k s₀ u₀ a' h₀).2⟩
        · have Hz := ha0 k hk s u
          rw [Hz] at ha'
          simp at ha'
      · intro k s u h
        by_cases hk : k.card=p
        · have hEq : a k=Classical.choose (prim k hk) := dif_pos hk
          rw [hEq]
          apply (Classical.choose_spec (prim k hk)).2.1
          have hdZ : (p:ℤ)+j=d := by exact_mod_cast hdp
          rw [hk] at h
          omega
        · exact ha0 k hk s u
    let c' (k : Finset K) (s : Finset I) (u : Finset J) :=
      c k s u-segreCechKoszulTotalDifferential w a k s u
    have hc' : ValidSegreLaurentTotalGrid (t:ℤ) (-1) c' := by
      have haD := valid_segre_laurent_total_differential haGrid w hw
      have H : (-2:ℤ)+1=(-1) := by norm_num
      rw [H] at haD
      exact valid_segre_laurent_total_grid_sub hc haD
    refine ⟨c',hc',?_,?_⟩
    · intro k s u h
      change c k s u-(segreKoszulVertical (R:=SegreLaurentRing I J R) a k s u+
        (-1:SegreLaurentRing I J R)^(s.card+u.card)*segreKoszulHorizontal w a k s u)=0
      rw [segre_koszul_horizontal_vanishes_on_or_below_first_column w a p haP k s u (by omega),mul_zero,add_zero]
      by_cases hk : k.card=p
      · have haEq : a k=Classical.choose (prim k hk) := dif_pos hk
        have hV : segreKoszulVertical a k s u=c k s u := by
          change productCechDifferential (R:=SegreLaurentRing I J R) (a k) s u=_
          rw [←productCechLaurentDifferential_ring_eq,haEq,(Classical.choose_spec (prim k hk)).2.2.2 s u]
        rw [hV,sub_self]
      · have h' : k.card<p := by omega
        rw [hcP k s u h',segre_koszul_vertical_vanishes_below_first_column (R:=SegreLaurentRing I J R) a p haP k s u h',sub_zero]
    · funext k s u
      change segreCechKoszulTotalDifferential w
        (fun k s u => c k s u-segreCechKoszulTotalDifferential w a k s u) k s u=f k s u
      have hSub : segreCechKoszulTotalDifferential w
          (fun k s u => c k s u-segreCechKoszulTotalDifferential w a k s u) k s u =
          segreCechKoszulTotalDifferential w c k s u-
            segreCechKoszulTotalDifferential w (segreCechKoszulTotalDifferential w a) k s u := by
        unfold segreCechKoszulTotalDifferential segreKoszulVertical segreKoszulHorizontal
          productCechDifferential cechIncidenceDifferential weightedKoszulDifferential
        simp only [mul_sub,Finset.sum_sub_distrib]
        ring
      rw [hSub,actual_segre_cech_koszul_total_differential_square_zero,sub_zero,hcf]
  have H (p : ℕ) (hp : p≤d) : ∃ c : SegreLaurentTotalGrid I J K R,
      ValidSegreLaurentTotalGrid (t:ℤ) (-1) c ∧
      vanishesBelowKoszulWedge p c ∧ segreCechKoszulTotalDifferential w c=f := by
    induction p with
    | zero => exact ⟨b,hb,(fun _ _ _ h => (Nat.not_lt_zero _ h).elim),hEq⟩
    | succ p ih =>
      obtain ⟨c,hc,hP,hE⟩ := ih (by omega)
      exact remove p (by omega) c hc hP hE
  obtain ⟨c,hc,hP,hE⟩ := H d le_rfl
  have cZero : c=0 := by
    funext k s u
    by_cases hk : k.card<d
    · exact hP k s u hk
    · have hK : k.card=d := le_antisymm (Finset.card_le_univ k) (by omega)
      apply Finsupp.ext
      intro a
      change c k s u a=0
      apply Classical.byContradiction
      intro hCoeff
      have hSupport : a∈(c k s u).support := Finsupp.mem_support_iff.mpr hCoeff
      have hChart := (hc.cell k s u a hSupport).1
      have hS := Finset.card_pos.mpr hChart.2.2.1
      have hT := Finset.card_pos.mpr hChart.2.2.2
      have Hz := hc.grade k s u (by rw [hK]; omega)
      exact hCoeff (by rw [Hz,Finsupp.zero_apply])
  rw [←hE,cZero]
  funext k s u
  simp [segreCechKoszulTotalDifferential,segreKoszulVertical,segreKoszulHorizontal,
    productCechDifferential,cechIncidenceDifferential,weightedKoszulDifferential]

#print axioms actual_segre_laurent_top_wedge_edge_no_nonzero_boundary
end PPTRank
