import Suite.RankV10DerivativeDirectionCharts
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

/-- The union of actual old normal images in three-by-n Gram geometry,
including zero, lies in finitely many affine polynomial images with at
most n+1 parameters each. It adds the one scale coordinate to the
verified projective charts. -/
theorem actual_old_derivative_cones_low_parameter
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A = 3)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ (L : Type) (_ : Fintype L) (I : L → Type) (ft : ∀ l, Fintype (I l))
      (F : ∀ l, Fin (Module.finrank ℂ E) → MvPolynomial (I l) ℂ),
      (∀ l, @Fintype.card (I l) (ft l) ≤ Module.finrank ℂ B + 1) ∧
      (∃ l t, (fun k => MvPolynomial.eval t (F l k)) = 0) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → C x y = 0 → ∀ z,
        z ∈ LinearMap.range (productBilinearDifferential C x y) →
        ∃ l t, (Module.finBasis ℂ E).equivFun z = fun k => MvPolynomial.eval t (F l k) := by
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
  let ee := Module.finBasis ℂ E
  let lin (l : L) (a : R l) (k : Fin (Module.finrank ℂ E)) :=
    ee.equivFun ((er l a : Ri l) : E) k
  let bil (l : L) (a : U l) (b : Y l) (k : Fin (Module.finrank ℂ E)) :=
    ee.equivFun (C (ea l a.succ) (eb l b)) k
  let Charts := Option (Σ l : L, (R l ⊕ U l) × Y l)
  letI : Fintype Charts := inferInstanceAs (Fintype (Option (Σ l : L, (R l ⊕ U l) × Y l)))
  let I : Charts → Type
    | none => Unit
    | some c => Unit ⊕ ({a : R c.1 ⊕ U c.1 // a ≠ c.2.1} ⊕ {b : Y c.1 // b ≠ c.2.2})
  let ft (l : Charts) : Fintype (I l) := by
    cases l with
    | none => exact inferInstanceAs (Fintype Unit)
    | some c =>
      change Fintype (Unit ⊕ ({a : R c.1 ⊕ U c.1 // a ≠ c.2.1} ⊕ {b : Y c.1 // b ≠ c.2.2}))
      infer_instance
  let F (c : Charts) (k : Fin (Module.finrank ℂ E)) : MvPolynomial (I c) ℂ :=
    match c with
    | none => 0
    | some q => MvPolynomial.X (Sum.inl ()) * MvPolynomial.rename Sum.inr
        (linearPlusBilinearChart (lin q.1) (bil q.1) q.2.1 q.2.2 k)
  refine ⟨Charts,inferInstance,I,ft,F,?_,⟨none,fun _ => 0,by simp [F] <;> rfl⟩,?_⟩
  · intro c
    cases c with
    | none =>
      change Fintype.card Unit ≤ Module.finrank ℂ B + 1
      simp
    | some q =>
      have hR : 0 < Fintype.card (R q.1 ⊕ U q.1) := Fintype.card_pos_iff.mpr ⟨q.2.1⟩
      have hY : 0 < Fintype.card (Y q.1) := Fintype.card_pos_iff.mpr ⟨q.2.2⟩
      have hdim := (C q.1.1).finrank_range_add_finrank_ker
      change Module.finrank ℂ (Ri q.1) + Module.finrank ℂ (Bi q.1) = Module.finrank ℂ B at hdim
      change Fintype.card (Unit ⊕ ({a : R q.1 ⊕ U q.1 // a ≠ q.2.1} ⊕ {b : Y q.1 // b ≠ q.2.2})) ≤ _
      rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_subtype_compl (fun a => a=q.2.1),
        Fintype.card_subtype_compl (fun a => a=q.2.2),Fintype.card_subtype_eq,Fintype.card_subtype_eq]
      simp only [R,U,Y,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at *
      omega
  intro x y hx0 hy0 hxy z hzR
  obtain ⟨⟨a,b⟩,rfl⟩ := hzR
  obtain ⟨l,hl,hal,hyK⟩ := (hrect x y hx0 hy0).mp hxy
  let i : L := ⟨l,hl⟩
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hal
  let z := C a y + C x b
  by_cases hz : z = 0
  · exact ⟨none,fun _ => 0,by simp [z] at hz; simp [productBilinearDifferential,hz,F,ee] <;> rfl⟩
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
  have hz' : ee.equivFun z ≠ 0 := fun h => hz (ee.equivFun.injective (by simpa using h))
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
  have hzexp (k : Fin (Module.finrank ℂ E)) : ee.equivFun z k =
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
    rw [hbexp, map_sum, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp [bil,mul_assoc]
  obtain ⟨a₀,b₀,s₀,t₀,hs₀,ht₀⟩ := linear_plus_bilinear_directions_cover_by_polynomial_charts
    (lin i) (bil i) rc uc yc hy' (ee.equivFun z) hz' hzexp
  let c : Charts := some ⟨i,(a₀,b₀)⟩
  let args : I c → ℂ := Sum.elim (fun _ => s₀) t₀
  refine ⟨c,args,?_⟩
  funext k
  change ee.equivFun z k = MvPolynomial.eval args (F c k)
  rw [ht₀ k]
  change s₀ * MvPolynomial.eval t₀ (linearPlusBilinearChart (lin i) (bil i) a₀ b₀ k) =
    MvPolynomial.eval args (MvPolynomial.X (Sum.inl ()) * MvPolynomial.rename Sum.inr
      (linearPlusBilinearChart (lin i) (bil i) a₀ b₀ k))
  rw [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_rename]
  rfl

#print axioms actual_old_derivative_cones_low_parameter
end PPTRank
