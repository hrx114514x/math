import Suite.PPTProductZerosGeneralDegreeTriangleCoefficients
import Suite.PPTProductZerosMonomialTransport

namespace LeanSuite.PPTSlot
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {B : Type} [Fintype B] [LinearOrder B]

def seedRealTriangleEval (n : ℕ) (d : Fin (n+1)→ℝ) :
    Matrix (Sym2 (Fin (n+1))) (Sym2 (Fin (n+1))) ℝ :=
  Matrix.of fun i j =>
    (seedSourceBaseZT d j).1 ^ (pencilTriangleExponents n i).1 *
      (seedSourceBaseZT d j).2 ^ (pencilTriangleExponents n i).2

theorem seed_real_triangle_eval_det_nonzero (n : ℕ) (d : Fin (n+1)→ℝ)
    (dp : ∀ k,0 < d k) (dh : Function.Injective d) :
    (seedRealTriangleEval n d).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.vecMul_surjective_iff_isUnit.mp
  intro v
  obtain ⟨P,deg,eval⟩ := seed_actual_labels_base_evaluation_surjective d dp dh v
  have d0 : P.totalDegree≤n := by simpa using deg
  refine ⟨fun q=>P.coeff (pencilTriangleFinsupp n q),?_⟩
  funext j
  rw [←eval j,pencil_eval_triangle_coefficients n P d0]
  rfl

private theorem triangle_inf_map {n : ℕ} (a : Fin (n+1) ↪o B) (Q : Sym2 (Fin (n+1))) :
    seedSymInf (Sym2.map a Q) = a (seedSymInf Q) := by
  induction Q using Sym2.ind with
  | _ i j =>
    change min (a i) (a j)=a (min i j)
    exact (a.monotone.map_min).symm

private theorem triangle_sup_map {n : ℕ} (a : Fin (n+1) ↪o B) (Q : Sym2 (Fin (n+1))) :
    seedSymSup (Sym2.map a Q) = a (seedSymSup Q) := by
  induction Q using Sym2.ind with
  | _ i j =>
    change max (a i) (a j)=a (max i j)
    exact (a.monotone.map_max).symm

def pencilTriangleEmbeddedLabels {n : ℕ} (a : Fin (n+1) ↪o B) : Sym2 (Fin (n+1))↪Sym2 B :=
  ⟨Sym2.map a,Sym2.map.injective a.injective⟩

theorem pencil_embedded_base_chart_coords {n : ℕ} (a : Fin (n+1) ↪o B)
    (d : B→ℝ) (i₀ : B) (q : Sym2 (Fin (n+1))) :
    let u := seedHzeroLabeledLift d i₀ (Sym2.map a q) (d i₀:ℂ)
    let z := seedSourceBaseZT (d∘a) q
    (u.2.1,u.2.2.1) = ((z.1:ℂ),(z.2:ℂ)) := by
  simp only [seedHzeroLabeledLift,seedSourceBaseZT,seed_hzero_base_update_identity,
    triangle_inf_map,triangle_sup_map,a.injective.eq_iff,Function.comp_apply]
  split_ifs <;> push_cast <;> congr 1 <;> ring

/-- The literal all-degree nonzero base minor: choose the true
unordered labels on any embedded n+1 rates, not a substituted grid. -/
theorem pencil_general_degree_embedded_base_minor {n : ℕ} (a : Fin (n+1) ↪o B)
    (d : B→ℝ) (dp : ∀ k,0<d k) (dh : Function.Injective d) (i₀ : B) :
    seedFamilyMonomialDet (pencilTriangleExponents n) (pencilTriangleEmbeddedLabels a)
      (fun Q=>seedHzeroLabeledLift d i₀ Q (d i₀:ℂ)) ≠ 0 := by
  classical
  let M := seedRealTriangleEval n (d∘a)
  have md : M.det≠0 := seed_real_triangle_eval_det_nonzero n (d∘a)
    (fun k=>dp (a k)) (dh.comp a.injective)
  have eq : seedFamilyMonomialDet (pencilTriangleExponents n) (pencilTriangleEmbeddedLabels a)
      (fun Q=>seedHzeroLabeledLift d i₀ Q (d i₀:ℂ)) =
      (Complex.ofRealHom.mapMatrix M).det := by
    unfold seedFamilyMonomialDet
    congr 1
    ext i j
    have p := pencil_embedded_base_chart_coords a d i₀ j
    have p₁ := congrArg Prod.fst p
    have p₂ := congrArg Prod.snd p
    dsimp only at p₁ p₂
    change (seedHzeroLabeledLift d i₀ (Sym2.map a j) (d i₀:ℂ)).2.1 ^ _ *
      (seedHzeroLabeledLift d i₀ (Sym2.map a j) (d i₀:ℂ)).2.2.1 ^ _ =
      (((seedSourceBaseZT (d∘a) j).1 ^ _ * (seedSourceBaseZT (d∘a) j).2 ^ _ : ℝ):ℂ)
    rw [p₁,p₂,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
  rw [eq,←RingHom.map_det]
  exact fun h=>md (Complex.ofReal_injective h)

#print axioms seed_real_triangle_eval_det_nonzero
#print axioms pencil_general_degree_embedded_base_minor
end
end LeanSuite.PPTSlot
