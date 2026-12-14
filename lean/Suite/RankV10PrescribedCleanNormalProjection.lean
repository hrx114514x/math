import Suite.RankV10GenericCleanNormalProjection
import Suite.RankV10FiniteZeroRectangles
import Suite.RankV10ProductZeroDifferential

open scoped InnerProductSpace Matrix BigOperators
namespace PPTRank
set_option maxHeartbeats 2700000

private theorem extension_to_three_basis
    {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (hA : Module.finrank ℂ A = 3) (x : A) (hx : x ≠ 0) :
    ∃ e : Basis (Fin 3) ℂ A, e 0 = x := by
  classical
  have hx' : LinearIndepOn ℂ id ({x} : Set A) := (linearIndepOn_singleton_iff (R := ℂ)).mpr hx
  let I := hx'.extend (Set.subset_univ _)
  let b : Basis I ℂ A := Basis.extend hx'
  let i : I := ⟨x,hx'.subset_extend (Set.subset_univ _) (Set.mem_singleton x)⟩
  letI : Finite I := b.linearIndependent.finite
  letI : Fintype I := Fintype.ofFinite I
  have hc : Fintype.card I = 3 := (Module.finrank_eq_card_basis b).symm.trans hA
  let e := Fintype.equivFinOfCardEq hc
  let f := e.trans (Equiv.swap (e i) 0)
  have he : f i = 0 := by simp [f]
  refine ⟨b.reindex f,?_⟩
  rw [Basis.reindex_apply,show f.symm 0 = i from f.injective (by simp [he])]
  exact Basis.extend_apply_self hx' i

/-- A prescribed linear preprojection that kills no old normal direction
can be followed by a projection to n+1 coordinates preserving every
actual clean normal image. A vector outside the old normal images may
therefore be killed first by quotienting out its line; a nonzero open
condition on the final projection entries can be kept. -/
theorem prescribed_preprojection_preserves_all_clean_normal_images
    {A B E E' F : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A = 3)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (T : E →ₗ[ℂ] F)
    (hT : ∀ x y, x ≠ 0 → y ≠ 0 → C x y = 0 →
        Disjoint (LinearMap.ker T) (LinearMap.range (productBilinearDifferential C x y)))
    (G : MvPolynomial (Fin (Module.finrank ℂ B + 1) × Fin (Module.finrank ℂ F)) ℂ)
    (hG : G ≠ 0) :
    ∃ Q : Fin (Module.finrank ℂ B + 1) × Fin (Module.finrank ℂ F) → ℂ,
      MvPolynomial.eval Q G ≠ 0 ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → C x y = 0 →
        Disjoint (LinearMap.ker ((Matrix.of (fun i j => Q (i,j))).mulVecLin.comp
          ((Module.finBasis ℂ F).equivFun.toLinearMap.comp T)))
          (LinearMap.range (productBilinearDifferential C x y)) := by
  classical
  obtain ⟨t,ht,hrect⟩ := three_dimensional_gram_product_zeros_finite_rectangles C Cp g hA htwo
  let L := {x : A // x ∈ t}
  letI : Fintype L := inferInstanceAs (Fintype (↑t : Set A))
  let Bi (l : L) := LinearMap.ker (C l.1)
  let Ri (l : L) := LinearMap.range (C l.1)
  let R (l : L) := Fin (Module.finrank ℂ (Ri l))
  let U (_ : L) := Fin 2
  let Y (l : L) := Fin (Module.finrank ℂ (Bi l))
  letI (l : L) : Fintype (R l) := by dsimp only [R]; infer_instance
  letI (l : L) : Fintype (U l) := by dsimp only [U]; infer_instance
  letI (l : L) : Fintype (Y l) := by dsimp only [Y]; infer_instance
  have hx (l : L) : l.1 ≠ 0 := by
    intro h
    have hn := (ht l.1 l.2).1
    simp [h] at hn
  choose ea hea using fun l => extension_to_three_basis hA l.1 (hx l)
  let er (l : L) := Module.finBasis ℂ (Ri l)
  let eb (l : L) := Module.finBasis ℂ (Bi l)
  let ee := Module.finBasis ℂ F
  let lin (l : L) (a : R l) (k : Fin (Module.finrank ℂ F)) :=
    ee.equivFun (T ((er l a : Ri l) : E)) k
  let bil (l : L) (a : U l) (b : Y l) (k : Fin (Module.finrank ℂ F)) :=
    ee.equivFun (T (C (ea l a.succ) (eb l b))) k
  have hdim (l : L) :
      Fintype.card (R l) + Fintype.card (U l) + Fintype.card (Y l) ≤
        Fintype.card (Fin (Module.finrank ℂ B + 1)) + 1 := by
    simp only [R,U,Y,Fintype.card_fin]
    have hr := (C l.1).finrank_range_add_finrank_ker
    change Module.finrank ℂ (Ri l) + Module.finrank ℂ (Bi l) = Module.finrank ℂ B at hr
    omega
  obtain ⟨Q,hQ,havoid⟩ := projection_preserves_clean_normal_families R U Y lin bil hdim G hG
  refine ⟨Q,hQ,fun x y hx0 hy0 hxy => Submodule.disjoint_def.mpr ?_⟩
  rintro _ hproj ⟨⟨a,b⟩,rfl⟩
  obtain ⟨l,hl,hal,hyK⟩ := (hrect x y hx0 hy0).mp hxy
  let i : L := ⟨l,hl⟩
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hal
  let z := C a y + C x b
  by_cases hz : z = 0
  · exact hz
  let y' : Bi i := ⟨y,hyK⟩
  let r' : Ri i := ⟨C l (s • b),⟨s • b,rfl⟩⟩
  let rc : R i → ℂ := (er i).repr r'
  let uc : U i → ℂ := fun j => (ea i).repr a j.succ
  let yc : Y i → ℂ := (eb i).repr y'
  have hy' : yc ≠ 0 := by
    intro h
    have hh := (eb i).sum_repr y'
    have hz' : y' = 0 := by
      rw [← hh]
      have he : (eb i).repr y' = 0 := Finsupp.ext (congrFun h)
      simp [he]
    exact hy0 (congrArg (fun y : Bi i => (y:B)) hz')
  have hTz : T z ≠ 0 := by
    intro h
    apply hz
    exact Submodule.disjoint_def.mp (hT x y hx0 hy0 hxy) z
      (LinearMap.mem_ker.mpr h) ⟨(a,b),rfl⟩
  have hz' : ee.equivFun (T z) ≠ 0 := fun h => hTz (ee.equivFun.injective (by simpa using h))
  have hyexp : (∑ c : Y i, yc c • (eb i c : B)) = y := by
    have he := congrArg (Bi i).subtype ((eb i).sum_repr y')
    simpa only [map_sum,map_smul] using he
  have hrexp : (∑ c : R i, rc c • (er i c : E)) = C x b := by
    have ht' := congrArg (Ri i).subtype ((er i).sum_repr r')
    change _ = C l (s • b) at ht'
    rw [← hs,map_smul,LinearMap.smul_apply]
    simpa only [map_sum,map_smul] using ht'
  have haexp : C a y = ∑ j : U i, uc j • C (ea i j.succ) y := by
    have ha' := congrArg (C.flip y) ((ea i).sum_repr a)
    rw [Fin.sum_univ_succ,map_add,map_smul] at ha'
    change ((ea i).repr a) 0 • C ((ea i) 0) y + _ = C a y at ha'
    rw [hea i, (show C l y = 0 from hyK),smul_zero,zero_add] at ha'
    simpa only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply] using ha'.symm
  have hzexp (k : Fin (Module.finrank ℂ F)) : ee.equivFun (T z) k =
      (∑ d : R i, rc d * lin i d k) + (∑ d : U i, ∑ c : Y i, uc d * yc c * bil i d c k) := by
    have hbexp (d : U i) : C (ea i d.succ) y =
        ∑ c : Y i, yc c • C (ea i d.succ) (eb i c) := by
      exact (congrArg (C (ea i d.succ)) hyexp).symm.trans (by simp [map_smul])
    simp only [z,haexp,← hrexp, map_add, map_sum, map_smul, Pi.add_apply,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [hbexp]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp [bil,mul_assoc]
  obtain ⟨j,hj⟩ := havoid i rc uc yc hy' (ee.equivFun (T z)) hz' hzexp
  have hp := congrFun (LinearMap.mem_ker.mp hproj) j
  exact False.elim (hj hp)

#print axioms prescribed_preprojection_preserves_all_clean_normal_images
end PPTRank
