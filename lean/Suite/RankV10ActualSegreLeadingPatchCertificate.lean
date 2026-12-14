import Suite.RankV10ActualSegreValidHorizontalAdvance
namespace PPTRank

/-- Geometric input to the global argument: true affine-local
primitives on coordinate intersections, with exact exterior degree
and no additional poles.  This is a local exactness or annihilation
claim, not any global cohomology/conservation assumption. -/
def SegreAffineLeadingPatchPrimitiveCertificate {I J K R : Type*}
    [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K] [CommRing R]
    (w : K→SegreLaurentRing I J R) (ell : SegreLaurentRing I J R) (threshold : ℕ) : Prop :=
  ∀ (s : Finset I) (t : Finset J),threshold ≤ s.card+t.card→
    ∀ i∈s,∀ j∈t,∀ (p : ℕ) (u v : ℤ) (c : Finset K→SegreLaurentRing I J R),
      p+s.card+t.card=Fintype.card K+2 →
      (∀ k,segreLaurentCell s t u v (c k)) →
      (∀ k,k.card≠p→c k=0) →
      (∀ k,weightedKoszulDifferential w c k=0) →
      ∃ a : Finset K→SegreLaurentRing I J R,
        (∀ k,segreAffineLaurentCoefficients s t i j (a k)) ∧
        (∀ k,k.card+1≠p→a k=0) ∧
        ∀ k,weightedKoszulDifferential (fun z => segreLaurentDehomogenize i j (w z)) a k=
          segreLaurentDehomogenize i j (ell*c k)

/-- The leading Čech row of an actual total cocycle is a genuine local
horizontal cocycle, and the verified affine data advances the whole
total filtration once. -/
theorem segre_actual_total_cech_advances_from_leading_local_certificate
    {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K]
    [LinearOrder I] [LinearOrder J] [LinearOrder K] [CommRing R]
    (w : K→SegreLaurentRing I J R)
    (hw : ∀ k,∀ a∈(w k).support,
      (∀ q,0≤a.1 q) ∧ (∀ q,0≤a.2 q) ∧ (∑ q,a.1 q)=1 ∧ (∑ q,a.2 q)=1)
    (ell : SegreLaurentRing I J R) (τ r : ℤ)
    (hell : ∀ a∈ell.support,
      (∀ q,0≤a.1 q) ∧ (∀ q,0≤a.2 q) ∧ (∑ q,a.1 q)=r ∧ (∑ q,a.2 q)=0)
    (p threshold : ℕ) (hp : p ≤ Fintype.card K+2) (hThresh : threshold ≤ p)
    (c : SegreLaurentTotalGrid I J K R) (hc : ValidSegreLaurentTotalGrid τ 0 c)
    (hBelow : vanishesBelowTotalCechCard p c)
    (hZero : segreCechKoszulTotalDifferential w c=0)
    (certificate : SegreAffineLeadingPatchPrimitiveCertificate w ell threshold) :
    ∃ b : SegreLaurentTotalGrid I J K R,
      ValidSegreLaurentTotalGrid (r+τ) (-1) b ∧
      ValidSegreLaurentTotalGrid (r+τ) 0
        (fun k s t => ell*c k s t-segreCechKoszulTotalDifferential w b k s t) ∧
      vanishesBelowTotalCechCard (p+1)
        (fun k s t => ell*c k s t-segreCechKoszulTotalDifferential w b k s t) := by
  apply actual_segre_valid_total_cech_advances_from_affine_patch_primitives w hw ell τ r hell p hp c hc hBelow
  intro s t hst i hi j hj
  let d := Fintype.card K
  let q := d+2-p
  have hQ : q+p=d+2 := by dsimp [q,d]; omega
  have hQz : (q:ℤ)+p=d+2 := by exact_mod_cast hQ
  have hDeg (k : Finset K) (hk : k.card≠q) : c k s t=0 := by
    apply hc.grade
    exact fun hh => hk (by omega)
  have hCell (k : Finset K) :
      segreLaurentCell s t (τ+((q:ℤ)-d)) ((q:ℤ)-d) (c k s t) := by
    by_cases h : k.card=q
    · simpa [h,d] using hc.cell k s t
    · rw [hDeg k h]
      exact segre_laurent_cell_zero _ _ _ _
  have hClosed (k : Finset K) : weightedKoszulDifferential w (fun k => c k s t) k=0 := by
    have Hz := congrFun (congrFun (congrFun hZero k) s) t
    change segreKoszulVertical c k s t+(-1:SegreLaurentRing I J R)^(s.card+t.card)*
      weightedKoszulDifferential w (fun k => c k s t) k=0 at Hz
    rw [segre_koszul_vertical_vanishes_on_or_below_first_cech_card c p hBelow k s t hst.le,zero_add] at Hz
    have hSq : (-1:SegreLaurentRing I J R)^(s.card+t.card)*
        (-1:SegreLaurentRing I J R)^(s.card+t.card)=1 := by rw [←mul_pow]; simp
    have H := congrArg (fun x : SegreLaurentRing I J R => (-1:SegreLaurentRing I J R)^(s.card+t.card)*x) Hz
    dsimp only at H
    rwa [←mul_assoc,hSq,one_mul,mul_zero] at H
  exact certificate s t (hst.symm ▸ hThresh) i hi j hj q _ _ (fun k => c k s t) (by omega) hCell hDeg hClosed

#print axioms segre_actual_total_cech_advances_from_leading_local_certificate
end PPTRank
