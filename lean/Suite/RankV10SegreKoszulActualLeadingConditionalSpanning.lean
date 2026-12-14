import Suite.RankV10ActualSegreLeadingPatchCertificate
import Suite.RankV10ActualSegreTopWedgeEdgeInjective
import Suite.RankV10ActualSegreAmbientEdge
namespace PPTRank
open scoped BigOperators

private theorem segre_total_differential_add_grid
    {I J K R : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K] [CommRing R]
    (w : K→R) (a b : Finset K→Finset I→Finset J→R)
    (k : Finset K) (s : Finset I) (t : Finset J) :
    segreCechKoszulTotalDifferential w (fun k s t => a k s t+b k s t) k s t=
      segreCechKoszulTotalDifferential w a k s t+segreCechKoszulTotalDifferential w b k s t := by
  unfold segreCechKoszulTotalDifferential segreKoszulHorizontal segreKoszulVertical
    productCechDifferential cechIncidenceDifferential weightedKoszulDifferential
  simp only [mul_add,Finset.sum_add_distrib]
  ring

private theorem segre_total_differential_sub_grid
    {I J K R : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K] [CommRing R]
    (w : K→R) (a b : Finset K→Finset I→Finset J→R)
    (k : Finset K) (s : Finset I) (t : Finset J) :
    segreCechKoszulTotalDifferential w (fun k s t => a k s t-b k s t) k s t=
      segreCechKoszulTotalDifferential w a k s t-segreCechKoszulTotalDifferential w b k s t := by
  unfold segreCechKoszulTotalDifferential segreKoszulHorizontal segreKoszulVertical
    productCechDifferential cechIncidenceDifferential weightedKoszulDifferential
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

private theorem segre_valid_add_grid
    {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K] [CommRing R]
    {τ n : ℤ} {a b : SegreLaurentTotalGrid I J K R}
    (ha : ValidSegreLaurentTotalGrid τ n a) (hb : ValidSegreLaurentTotalGrid τ n b) :
    ValidSegreLaurentTotalGrid τ n (fun k s t => a k s t+b k s t) := by
  constructor
  · intro k s t
    exact segre_laurent_cell_add (ha.cell k s t) (hb.cell k s t)
  · intro k s t h
    simp [ha.grade k s t h,hb.grade k s t h]

private theorem segre_edge_multiplication
    {I J K R : Type*} [Fintype K] [CommRing R]
    (x y : SegreLaurentRing I J R) (k : Finset K) (s : Finset I) (t : Finset J) :
    segreAmbientLaurentEdge (x*y) k s t=x*segreAmbientLaurentEdge y k s t := by
  classical
  unfold segreAmbientLaurentEdge
  split_ifs <;> simp

/-- The entire global Čech–Koszul contradiction on the literal
bilinear-section grid, conditional only on the two concrete affine
horizontal primitive properties. No Chern number, degree of a
projected intersection, conservation identity, or spectral sequence
is supplied as an input. -/
theorem actual_segre_koszul_global_contradiction_from_leading_affine_primitives
    {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J]
    [LinearOrder I] [LinearOrder J] [LinearOrder K] [CommRing R] [Nontrivial R]
    (hD : Fintype.card K=Fintype.card I+Fintype.card J-2)
    (w : K→SegreLaurentRing I J R)
    (hw : ∀ k,∀ a∈(w k).support,
      (∀ q,0≤a.1 q) ∧ (∀ q,0≤a.2 q) ∧ (∑ q,a.1 q)=1 ∧ (∑ q,a.2 q)=1)
    (i₀ : I)
    (annihilation : SegreAffineLeadingPatchPrimitiveCertificate w (segreFirstCoordinate i₀) 0)
    (exactness : SegreAffineLeadingPatchPrimitiveCertificate w 1 (Fintype.card J+1)) :
    False := by
  classical
  let d := Fintype.card K
  let b := Fintype.card J
  let L := b-1
  let ell : SegreLaurentRing I J R := segreFirstCoordinate i₀
  have hI : 0<Fintype.card I := Fintype.card_pos
  have hJ : 0<b := Fintype.card_pos
  have hD' : d=Fintype.card I+b-2 := hD
  have hL : L+1=b := by dsimp [L]; omega
  have hLd : L ≤ d := by omega
  let edge (n : ℕ) : SegreLaurentTotalGrid I J K R := segreAmbientLaurentEdge (ell^n)
  have edgeValid (n : ℕ) : ValidSegreLaurentTotalGrid (n:ℤ) 0 (edge n) :=
    segre_ambient_laurent_edge_valid _ _ (segre_first_coordinate_power_nonzero_and_bidegree (R:=R) (J:=J) i₀ n).2
  have ellVal : ∀ a∈ell.support,(∀ q,0≤a.1 q) ∧ (∀ q,0≤a.2 q) ∧ (∑ q,a.1 q)=1 ∧ (∑ q,a.2 q)=0 := by
    simpa [ell] using (segre_first_coordinate_power_nonzero_and_bidegree (R:=R) (J:=J) i₀ 1).2
  have oneVal : ∀ a∈(1:SegreLaurentRing I J R).support,
      (∀ q,0≤a.1 q) ∧ (∀ q,0≤a.2 q) ∧ (∑ q,a.1 q)=0 ∧ (∑ q,a.2 q)=0 := by
    simpa using (segre_first_coordinate_power_nonzero_and_bidegree (R:=R) (J:=J) i₀ 0).2
  let state (n p : ℕ) := ∃ a : SegreLaurentTotalGrid I J K R,
    ValidSegreLaurentTotalGrid (n:ℤ) (-1) a ∧
    vanishesBelowTotalCechCard p
      (fun k s t => edge n k s t-segreCechKoszulTotalDifferential w a k s t)
  have edgeValidDiff (n : ℕ) (a : SegreLaurentTotalGrid I J K R)
      (ha : ValidSegreLaurentTotalGrid (n:ℤ) (-1) a) :
      ValidSegreLaurentTotalGrid (n:ℤ) 0
        (fun k s t => edge n k s t-segreCechKoszulTotalDifferential w a k s t) := by
    have hD := valid_segre_laurent_total_differential ha w hw
    have hZ : (-1:ℤ)+1=0 := by norm_num
    rw [hZ] at hD
    exact valid_segre_laurent_total_grid_sub (edgeValid n) hD
  have edgeClosedDiff (n : ℕ) (a : SegreLaurentTotalGrid I J K R) :
      segreCechKoszulTotalDifferential w
        (fun k s t => edge n k s t-segreCechKoszulTotalDifferential w a k s t)=0 := by
    funext k s t
    rw [segre_total_differential_sub_grid,actual_segre_cech_koszul_total_differential_square_zero,sub_zero]
    exact congrFun (congrFun (congrFun (segre_ambient_laurent_edge_actual_cycle w (ell^n)) k) s) t
  have start : state 0 2 := by
    refine ⟨0,?_,?_⟩
    · exact ⟨(fun _ _ _ => segre_laurent_cell_zero _ _ _ _),(fun _ _ _ _ => rfl)⟩
    · intro k s t h
      have hZ : segreCechKoszulTotalDifferential w (0:SegreLaurentTotalGrid I J K R) k s t=0 := by
        simp [segreCechKoszulTotalDifferential,segreKoszulVertical,segreKoszulHorizontal,
          productCechDifferential,cechIncidenceDifferential,weightedKoszulDifferential]
      change edge 0 k s t-segreCechKoszulTotalDifferential w 0 k s t=0
      rw [hZ,sub_zero]
      change segreAmbientLaurentEdge (ell^0) k s t=0
      simpa [segreAmbientLaurentEdge,show ¬(s.card=1 ∧ t.card=1) by omega]
  have power (n : ℕ) (hn : n ≤ L) : state n (n+2) := by
    induction n with
    | zero => exact start
    | succ n ih =>
      obtain ⟨a,ha,hA⟩ := ih (by omega)
      let c (k : Finset K) (s : Finset I) (t : Finset J) :=
        edge n k s t-segreCechKoszulTotalDifferential w a k s t
      obtain ⟨v,hv,_,hV⟩ := segre_actual_total_cech_advances_from_leading_local_certificate
        w hw ell (n:ℤ) 1 ellVal (n+2) 0 (by omega) (Nat.zero_le _) c
        (edgeValidDiff n a ha) hA (edgeClosedDiff n a) annihilation
      let a' (k : Finset K) (s : Finset I) (t : Finset J) := ell*a k s t+v k s t
      have ha' : ValidSegreLaurentTotalGrid ((n+1:ℕ):ℤ) (-1) a' := by
        have H := actual_segre_laurent_grid_global_multiplication_valid (n:ℤ) (-1) 1 ell ellVal a ha
        simpa [Nat.cast_add,add_comm (1:ℤ)] using segre_valid_add_grid H hv
      refine ⟨a',ha',?_⟩
      intro k s t h
      change edge (n+1) k s t-segreCechKoszulTotalDifferential w a' k s t=0
      have hx := hV k s t h
      change ell*(edge n k s t-segreCechKoszulTotalDifferential w a k s t)-
        segreCechKoszulTotalDifferential w v k s t=0 at hx
      have edgeStep : edge (n+1) k s t=ell*edge n k s t := by
        change segreAmbientLaurentEdge (ell^(n+1)) k s t=_
        rw [pow_succ',segre_edge_multiplication]
      rw [edgeStep]
      change ell*edge n k s t-
        segreCechKoszulTotalDifferential w (fun k s t => ell*a k s t+v k s t) k s t=0
      rw [segre_total_differential_add_grid,actual_total_koszul_differential_commutes_with_global_multiplication]
      rw [mul_sub] at hx
      rw [←sub_sub]
      exact hx
  have terminal (j : ℕ) (hj : L+2+j ≤ d+3) : state L (L+2+j) := by
    induction j with
    | zero => exact power L le_rfl
    | succ j ih =>
      obtain ⟨a,ha,hA⟩ := ih (by omega)
      let c (k : Finset K) (s : Finset I) (t : Finset J) :=
        edge L k s t-segreCechKoszulTotalDifferential w a k s t
      obtain ⟨v,hv,_,hV⟩ := segre_actual_total_cech_advances_from_leading_local_certificate
        w hw 1 (L:ℤ) 0 oneVal (L+2+j) (b+1) (by omega) (by omega) c
        (edgeValidDiff L a ha) hA (edgeClosedDiff L a) exactness
      let a' (k : Finset K) (s : Finset I) (t : Finset J) := a k s t+v k s t
      have ha' : ValidSegreLaurentTotalGrid (L:ℤ) (-1) a' := by
        exact segre_valid_add_grid ha (by simpa only [zero_add] using hv)
      refine ⟨a',ha',?_⟩
      intro k s t h
      change edge L k s t-
        segreCechKoszulTotalDifferential w (fun k s t => a k s t+v k s t) k s t=0
      have hz := hV k s t h
      change 1*(edge L k s t-segreCechKoszulTotalDifferential w a k s t)-
        segreCechKoszulTotalDifferential w v k s t=0 at hz
      rw [one_mul] at hz
      rw [segre_total_differential_add_grid,←sub_sub]
      exact hz
  let j := d+3-(L+2)
  have hLast : L+2+j=d+3 := by dsimp [j]; omega
  obtain ⟨a,ha,hA⟩ := terminal j (by omega)
  rw [hLast] at hA
  have hEq : segreCechKoszulTotalDifferential w a=edge L := by
    funext k s t
    have hs : s.card≤Fintype.card I := Finset.card_le_univ s
    have ht : t.card≤Fintype.card J := Finset.card_le_univ t
    exact (sub_eq_zero.mp (hA k s t (by change _ < d+3; omega))).symm
  have hTop (k : Finset K) (s : Finset I) (t : Finset J) (h : k.card < d) : edge L k s t=0 := by
    change segreAmbientLaurentEdge (ell^L) k s t=0
    apply if_neg
    rintro ⟨rfl,_,_⟩
    rw [Finset.card_univ] at h
    exact (Nat.lt_irrefl _) h
  have hEdge := actual_segre_laurent_top_wedge_edge_no_nonzero_boundary L (by omega) hD w hw a
    (edge L) ha hTop hEq
  exact (segre_first_coordinate_power_nonzero_and_bidegree (R:=R) (J:=J) i₀ L).1
    (segre_ambient_laurent_edge_eq_zero_only_if_section_zero (ell^L) hEdge)

#print axioms actual_segre_koszul_global_contradiction_from_leading_affine_primitives
end PPTRank
