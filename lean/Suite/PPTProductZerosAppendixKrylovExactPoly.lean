import Suite.PPTProductZerosAppendixKrylovDegree

open scoped Matrix BigOperators
namespace LeanSuite.PPTSlot
set_option maxHeartbeats 700000

private def appendixEvenPivot : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 3 4

private theorem appendixEvenPivot_det (M : Matrix (Fin 5) (Fin 5) ℤ) :
    (M.submatrix appendixEvenPivot id).det = M.det := by
  have h : Equiv.Perm.sign appendixEvenPivot = 1 := by
    unfold appendixEvenPivot
    rw [map_mul, Equiv.Perm.sign_swap (by decide : (0:Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (3:Fin 5) ≠ 4)]
    decide
  rw [Matrix.det_permute, h]
  simp

/-- Row multipliers, in ascending t=2,...,15 order; each row of the
array is a flattened lower-triangular integer multiplier. -/
private def appendixRestEliminationRows : Array (Array ℤ) := #[
  "1,0,0,0,0,0,1,0,0,0,-9365,231408,13,0,0,2387395866282,-49233799110024,-22890246047,18749,0,71953321897473261,-1340855369581673196,-919831120357183,-2002824809,2958356587431",
  "1,0,0,0,0,-1,58,0,0,0,-18641,371718,19,0,0,15825990262070,-267279800648328,-146216754213,116351,0,112948125882290523,-1714901469571639386,-1405482276026941,-2798077069,4314727093321",
  "1,0,0,0,0,-1,34,0,0,0,-897,11912,1,0,0,57556909222,-723017823312,-528762081,395,0,327388689910625,-3731119969276632,-4077775483619,-7630249,12103641091",
  "1,0,0,0,0,-3,82,0,0,0,-2803,14982,5,0,0,118753349178,-978796455120,-1123004459,761,0,2874915438257209,-22724167308694650,-36879761373879,-66566043,107165225747",
  "1,0,0,0,0,-1,25,0,0,0,-2671,-6801,8,0,0,2157804336994,-10782775678872,-21895686051,13273,0,9333991925876913,-53020416441821940,-126968401361275,-224550133,364852902067",
  "1,0,0,0,0,-5,122,0,0,0,-8175,-71518,37,0,0,5388078740594,-26745628488168,-61967571159,35173,0,152645407637385643,-953519580615593538,-2267797522494109,-3922300997,6481684961273",
  "1,0,0,0,0,-3,74,0,0,0,-29611,-358512,179,0,0,24297694830,-320923901088,-343279393,211,0,877848929120877,-10560259730394864,-14677599909139,-24222761,41731710399",
  "1,0,0,0,0,-7,178,0,0,0,-37217,-464838,271,0,0,10619976693998,-480471198119328,-211493320209,172715,0,140136562342868945,-3796234656198069954,-2721865197485743,-4060942523,7653750335707",
  "1,0,0,0,0,-2,53,0,0,0,-8001,-84536,65,0,0,994442674846,-178536098086200,-38116916973,47687,0,30823374767856949,-1813472462430908220,-721632373871479,-878184833,1984057943807",
  "1,0,0,0,0,-9,250,0,0,0,-8959,-64854,77,0,0,543656946,-14196532541688,-1713219559,3397,0,6122419044783441,-749128510407351870,-181324245744535,-143386391,479739839259",
  "1,0,0,0,0,-5,146,0,0,0,-11735,-38232,103,0,0,-69483369386,-37594048355568,-2906345289,8803,0,187341375809739,-46692812355885144,-7453666852097,-1449971,18667842689",
  "1,0,0,0,0,-11,338,0,0,0,-35727,31886,313,0,0,-4728965868070,-2015754433071216,-111167492091,480457,0,52461088645737193,-24226369552791574026,-2792681911052071,1414345381,6622999028771",
  "1,0,0,0,0,-3,97,0,0,0,-34693,171618,299,0,0,-1760461775106,-782242367873544,-33866677517,193175,0,7239503006241605,-3459005421292571508,-340572299461111,314842039,820742245999",
  "1,0,0,0,0,-1,34,0,0,0,-177941,1562694,1495,0,0,-26116274798314,-13939253466615960,-515526667653,3595727,0,134262257129221851,-24963550532173831410,-3121605901309261,493188443,9010179785353"
].map (fun s : String => (s.splitOn ",").toArray.map (fun x => x.toInt?.getD 0))

private def appendixRestElimination (t : Fin 14) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => ((appendixRestEliminationRows[t.val]?.getD #[])[5*i.val+j.val]?).getD 0

private def appendixRestParam (t : Fin 14) : ℤ := ((t.val+2 : ℕ) : ℤ)

private def appendixRestPermutedK (t : Fin 14) : Matrix (Fin 5) (Fin 5) ℤ :=
  (pencilAppendixKrylovAt (appendixRestParam t)).submatrix appendixEvenPivot id

private def appendixRestTarget (t : Fin 14) : ℤ :=
  pencilAppendixKrylovVandermonde * pencilAppendixEval (appendixRestParam t) pencilAppendixCoefficients

private theorem appendix_rest_triangular (t : Fin 14) (i j : Fin 5) (h : i < j) :
    appendixRestElimination t i j = 0 :=
  (show ∀ t i j, i < j → appendixRestElimination t i j = 0 from by native_decide) t i j h

private theorem appendix_rest_upper (t : Fin 14) (i j : Fin 5) (h : j < i) :
    (appendixRestElimination t*appendixRestPermutedK t) i j = 0 :=
  (show ∀ t i j, j < i → (appendixRestElimination t*appendixRestPermutedK t) i j = 0
    from by native_decide) t i j h

private theorem appendix_rest_diag_nonzero (t : Fin 14) :
    (∏ i, appendixRestElimination t i i) ≠ 0 :=
  (show ∀ t, (∏ i, appendixRestElimination t i i) ≠ 0 from by native_decide) t

private theorem appendix_rest_diag_eq (t : Fin 14) :
    (∏ i, (appendixRestElimination t*appendixRestPermutedK t) i i) =
    (∏ i, appendixRestElimination t i i)*appendixRestTarget t :=
  (show ∀ t, (∏ i, (appendixRestElimination t*appendixRestPermutedK t) i i) =
    (∏ i, appendixRestElimination t i i)*appendixRestTarget t from by native_decide) t

theorem pencil_appendix_krylov_remaining_fourteen (t : Fin 14) :
    (pencilAppendixKrylovAt (appendixRestParam t)).det =
      pencilAppendixKrylovVandermonde * pencilAppendixEval (appendixRestParam t) pencilAppendixCoefficients := by
  have h := appendix_fraction_free_triangular_certificate (appendixRestElimination t)
    (appendixRestPermutedK t) (appendixRestTarget t)
    (appendix_rest_triangular t) (appendix_rest_upper t)
    (appendix_rest_diag_nonzero t) (appendix_rest_diag_eq t)
  rw [appendixRestPermutedK, appendixEvenPivot_det] at h
  exact h

private theorem appendix_fin_sixteen_consumer (P : ℤ → Prop) (h0 : P 0) (h1 : P 1)
    (hr : ∀ t : Fin 14, P (appendixRestParam t)) (t : Fin 16) : P (t.val : ℤ) := by
  revert t
  refine Fin.cases (motive := fun i : Fin 16 => P (i.val : ℤ)) ?_ ?_
  · exact h0
  · refine Fin.cases (motive := fun i : Fin 15 => P (i.succ.val : ℤ)) ?_ ?_
    · exact h1
    · exact hr

theorem pencil_appendix_krylov_all_sixteen (t : Fin 16) :
    (pencilAppendixKrylovAt (t.val : ℤ)).det =
      pencilAppendixKrylovVandermonde * pencilAppendixEval (t.val : ℤ) pencilAppendixCoefficients :=
  appendix_fin_sixteen_consumer (fun x => (pencilAppendixKrylovAt x).det =
    pencilAppendixKrylovVandermonde * pencilAppendixEval x pencilAppendixCoefficients)
    pencil_appendix_krylov_det_zero pencil_appendix_krylov_det_one
    pencil_appendix_krylov_remaining_fourteen t

/-- Literal global integral polynomial identity from the verified triangular
certificates at 16 inputs, and the separately proved row-degree bound. -/
theorem pencil_appendix_exact_krylov_polynomial :
    pencilAppendixKPoly.det = Polynomial.C pencilAppendixKrylovVandermonde * pencilAppendixPoly :=
  pencil_appendix_exact_krylov_polynomial_of_sixteen_evals pencil_appendix_krylov_all_sixteen

#print axioms pencil_appendix_krylov_all_sixteen
#print axioms pencil_appendix_exact_krylov_polynomial
end LeanSuite.PPTSlot

