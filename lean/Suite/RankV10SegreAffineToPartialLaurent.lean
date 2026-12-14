import Suite.RankV10ActualAffineLaurentRing
import Suite.RankV10PartialLaurentLocalization
namespace PPTRank

abbrev SegrePuncturedChartVariables {I J : Type*} (i : I) (j : J) :=
  {a : I // a≠i}⊕{b : J // b≠j}

def segreAffineInvertedVariables {I J : Type*}
    (s : Finset I) (t : Finset J) (i : I) (j : J) :
    Set (SegrePuncturedChartVariables i j) :=
  {a | Sum.elim (fun a : {x : I // x≠i} => (a:I)∈s) (fun b : {y : J // y≠j} => (b:J)∈t) a}

def segreExtendChartExponents {I J : Type*} [DecidableEq I] [DecidableEq J]
    (i : I) (j : J) : (SegrePuncturedChartVariables i j→ℤ)→+SegreLaurentExponent I J where
  toFun a :=
    (fun x => if h : x≠i then a (Sum.inl ⟨x,h⟩) else 0,
     fun y => if h : y≠j then a (Sum.inr ⟨y,h⟩) else 0)
  map_zero' := by
    apply Prod.ext <;> funext x <;> simp
  map_add' a b := by
    apply Prod.ext <;> funext x <;> simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply] <;> split_ifs <;> simp

def segreRestrictChartExponents {I J : Type*} (i : I) (j : J) :
    SegreLaurentExponent I J→+(SegrePuncturedChartVariables i j→ℤ) where
  toFun a := Sum.elim (fun x => a.1 x) (fun y => a.2 y)
  map_zero' := by funext u; cases u <;> rfl
  map_add' a b := by funext u; cases u <;> rfl

theorem restrict_segre_extended_chart_exponents
    {I J : Type*} [DecidableEq I] [DecidableEq J] (i : I) (j : J)
    (a : SegrePuncturedChartVariables i j→ℤ) :
    segreRestrictChartExponents i j (segreExtendChartExponents i j a)=a := by
  funext x
  cases x with
  | inl x => simp [segreRestrictChartExponents,segreExtendChartExponents,x.2]
  | inr x => simp [segreRestrictChartExponents,segreExtendChartExponents,x.2]

theorem extend_segre_restricted_chart_exponents_of_pivots_zero
    {I J : Type*} [DecidableEq I] [DecidableEq J] (i : I) (j : J)
    (a : SegreLaurentExponent I J) (hi : a.1 i=0) (hj : a.2 j=0) :
    segreExtendChartExponents i j (segreRestrictChartExponents i j a)=a := by
  apply Prod.ext
  · funext x
    by_cases hx : x=i
    · subst x
      simp [segreExtendChartExponents,hi]
    · simp [segreExtendChartExponents,segreRestrictChartExponents,hx]
  · funext x
    by_cases hx : x=j
    · subst x
      simp [segreExtendChartExponents,hj]
    · simp [segreExtendChartExponents,segreRestrictChartExponents,hx]

/-- The actual affine Segre Laurent chart coefficient algebra and the
selected-variable partial Laurent coordinate algebra are literally
isomorphic via omission of the two normalized pivot coordinates. -/
noncomputable def actualSegreAffineLaurentRingEquivPartial
    {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (s : Finset I) (t : Finset J) (i : I) (j : J) :
    actualSegreAffineLaurentRing s t i j (R:=R) ≃+*
      partialLaurentSubalgebra (segreAffineInvertedVariables s t i j) (R:=R) := by
  classical
  let A := actualSegreAffineLaurentRing s t i j (R:=R)
  let B := partialLaurentSubalgebra (segreAffineInvertedVariables s t i j) (R:=R)
  let F := AddMonoidAlgebra.mapDomainRingHom R (segreRestrictChartExponents i j)
  let G := AddMonoidAlgebra.mapDomainRingHom R (segreExtendChartExponents i j)
  have hF (f : A) : F f.1∈B := by
    intro a ha x hx
    change a∈(Finsupp.mapDomain (segreRestrictChartExponents i j) f.1).support at ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    have H := (show segreAffineLaurentCoefficients s t i j f.1 from f.2) b hb
    cases x with
    | inl x =>
      change 0≤b.1 x
      apply le_of_not_gt
      intro hz
      have hMem : (x:I)∈cechLaurentNegativeSupport b.1 := by simp [cechLaurentNegativeSupport,hz]
      exact hx (H.2.2.1 hMem)
    | inr x =>
      change 0≤b.2 x
      apply le_of_not_gt
      intro hz
      have hMem : (x:J)∈cechLaurentNegativeSupport b.2 := by simp [cechLaurentNegativeSupport,hz]
      exact hx (H.2.2.2 hMem)
  have hG (f : B) : G f.1∈A := by
    intro a ha
    change a∈(Finsupp.mapDomain (segreExtendChartExponents i j) f.1).support at ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    have H := (show partialLaurentProperty _ f.1 from f.2) b hb
    refine ⟨by simp [segreExtendChartExponents],by simp [segreExtendChartExponents],?_,?_⟩
    · intro x hx
      by_cases he : x=i
      · simp [segreExtendChartExponents,cechLaurentNegativeSupport,he] at hx
      · apply Classical.byContradiction
        intro hn
        have hNot : Sum.inl (⟨x,he⟩:{a : I // a≠i})∉segreAffineInvertedVariables s t i j := hn
        have H0 := H _ hNot
        have hNeg : b (Sum.inl ⟨x,he⟩)<0 := by
          simpa [segreExtendChartExponents,cechLaurentNegativeSupport,he] using hx
        exact (not_lt_of_ge H0) hNeg
    · intro x hx
      by_cases he : x=j
      · simp [segreExtendChartExponents,cechLaurentNegativeSupport,he] at hx
      · apply Classical.byContradiction
        intro hn
        have hNot : Sum.inr (⟨x,he⟩:{a : J // a≠j})∉segreAffineInvertedVariables s t i j := hn
        have H0 := H _ hNot
        have hNeg : b (Sum.inr ⟨x,he⟩)<0 := by
          simpa [segreExtendChartExponents,cechLaurentNegativeSupport,he] using hx
        exact (not_lt_of_ge H0) hNeg
  let FF : A→+*B :=
    RingHom.codRestrict (F.comp A.val.toRingHom) _ hF
  have left (z : A) : G (F z.1)=z.1 := by
    change Finsupp.mapDomain _ (Finsupp.mapDomain _ z.1)=z.1
    rw [←Finsupp.mapDomain_comp]
    conv_rhs => rw [←Finsupp.mapDomain_id (v:=z.1)]
    apply Finsupp.mapDomain_congr
    intro a ha
    have H := (show segreAffineLaurentCoefficients s t i j z.1 from z.2) a ha
    exact extend_segre_restricted_chart_exponents_of_pivots_zero i j a H.1 H.2.1
  have right (z : B) : F (G z.1)=z.1 := by
    change Finsupp.mapDomain _ (Finsupp.mapDomain _ z.1)=z.1
    rw [←Finsupp.mapDomain_comp]
    conv_rhs => rw [←Finsupp.mapDomain_id (v:=z.1)]
    exact Finsupp.mapDomain_congr (fun a _ => restrict_segre_extended_chart_exponents i j a)
  refine RingEquiv.ofBijective FF ⟨?_,?_⟩
  · intro x y H
    apply Subtype.ext
    have He : F x.1=F y.1 := congrArg Subtype.val H
    rw [←left x,←left y,He]
  · intro z
    refine ⟨⟨G z.1,hG z⟩,?_⟩
    exact Subtype.ext (right z)

#print axioms actualSegreAffineLaurentRingEquivPartial
end PPTRank
