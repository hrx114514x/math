import Suite.RankV10ActualFintypeSumSubsingleton
import Suite.RankV10ActualPureSecondPeelingExists
import Suite.RankV10ActualCoreExternalLedger
import Suite.RankV10ActualOldPureBasisCount
namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators
set_option maxHeartbeats 6000000

/-- Group the actual peeled pure records by proportional first
functional, relative to the concrete retained core. This instantiates
the external ledger without taking its group data as hypotheses. -/
theorem actual_pure_packet_exports_external_geometry
    {A B E T : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E)
    (U : Submodule ℂ A) (D : ActualPureSecondPeeling (C.comp U.subtype))
    (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (core : ∀ u : U,f u=0→∀ b : D.retained,C u b=0)
    : letI := Classical.decPred (fun i : D.index => D.func i∉(LinearMap.ker f).dualAnnihilator)
    ∃ (Γ : Type) (hΓ : Fintype Γ), letI := hΓ
    ∃ (l : Γ→U→ₗ[ℂ]ℂ) (n : Γ→Type) (hn : ∀ j,Fintype (n j))
      (heq : ∀ j,DecidableEq (n j)) (_ : ∀ j,Nonempty (n j)),
      letI := hn
      letI := heq
    ∃ (emb : ∀ j,EuclideanSpace ℂ (n j)→ₗ[ℂ] B)
      (P : ∀ j,B→ₗ[ℂ] EuclideanSpace ℂ (n j))
      (J : ∀ j,EuclideanSpace ℂ (n j)→ₗᵢ[ℂ] E)
      (rem : B→ₗ[ℂ] B),
      (∀ j,l j∉(LinearMap.ker f).dualAnnihilator) ∧
      (∀ i j,i≠j→¬∃ c:ℂ,l i=c • l j) ∧
      (∀ j x,P j (emb j x)=x) ∧
      (∀ i j,i≠j→∀ x,P i (emb j x)=0) ∧
      (∀ (u : U) j x,C u (emb j x)=l j u • J j x) ∧
      (∀ b,b=rem b+∑ j,emb j (P j b)) ∧
      (∀ u : U,f u=0→∀ b,C u (rem b)=0) ∧
      (∀ b,rem b=b-∑ i : {i : D.index // D.func i∉(LinearMap.ker f).dualAnnihilator},
        D.coord i.1 b • D.column i.1) ∧
      (∀ j (b : D.retained),P j b=0) ∧
      (∀ i : D.index,D.func i∈(LinearMap.ker f).dualAnnihilator→∀ j,P j (D.column i)=0) := by
  classical
  let W := (LinearMap.ker f).dualAnnihilator
  let I := {i : D.index // D.func i∉W}
  let l (i : I) := D.func i.1
  let v (i : I) := D.gram i.1
  let s := Finset.univ.image (fun i : I => LinearMap.ker (l i))
  have hs : ∀ P ∈ s,P≠⊤ := by
    intro P hP he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hP
    exact D.func_ne_zero i.1 (LinearMap.ker_eq_top.mp he)
  obtain ⟨u₀,hu₀⟩ := exists_avoiding_finset_proper_complex_submodules s hs
  have hval (i : I) : l i u₀≠0 := fun h =>
    hu₀ (LinearMap.ker (l i)) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) h
  let μ (i : I) : U→ₗ[ℂ] ℂ := (l i u₀)⁻¹ • l i
  have hμ (i : I) : μ i u₀=1 := inv_mul_cancel₀ (hval i)
  let G := Set.range μ
  let tag : I → G := Set.rangeFactorization μ
  letI : Fintype G := Fintype.ofFinite G
  let n (j : G) := {i : I // tag i=j}
  letI (j : G) : Fintype (n j) := Fintype.ofFinite _
  letI (j : G) : DecidableEq (n j) := Classical.decEq _
  letI (j : G) : Nonempty (n j) := by
    obtain ⟨i,hi⟩ := j.2
    exact ⟨⟨i,Subtype.ext hi⟩⟩
  let sz (i : I) : ℂ := l i u₀
  let ez (i : I) : B := (sz i)⁻¹ • D.column i.1
  let coord (i : I) : B →ₗ[ℂ] ℂ :=
    sz i • D.coord i.1
  let P (j : G) : B →ₗ[ℂ] EuclideanSpace ℂ (n j) :=
    (WithLp.linearEquiv 2 ℂ (n j → ℂ)).symm.toLinearMap.comp (LinearMap.pi fun t : n j => coord t)
  let emb (j : G) : EuclideanSpace ℂ (n j) →ₗ[ℂ] B :=
    (∑ t : n j, (LinearMap.proj t).smulRight (ez t)).comp (WithLp.linearEquiv 2 ℂ (n j → ℂ)).toLinearMap
  have emb_eq (j : G) (x : EuclideanSpace ℂ (n j)) : emb j x=∑ t : n j, x t • ez t := by
    simp [emb,LinearMap.sum_apply,LinearMap.smulRight_apply]
  have P_eq (j : G) (y : B) (t : n j) : P j y t=coord t y := rfl
  have c_e (i k : I) : coord i (ez k)=if i=k then 1 else 0 := by
    change sz i * D.coord i.1 ((sz k)⁻¹ • D.column k.1)=_
    rw [map_smul,smul_eq_mul,D.coord_column]
    by_cases H : i=k
    · subst k
      simp [sz,hval i]
    · have H' : i.1≠k.1 := fun h => H (Subtype.ext h)
      simp [H,H']
  have c_emb (i : I) (j : G) (x : EuclideanSpace ℂ (n j)) :
      coord i (emb j x)=if h : tag i = j then x ⟨i,h⟩ else 0 := by
    rw [emb_eq,map_sum]
    simp only [map_smul,smul_eq_mul,c_e]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i,h⟩ : n j)]
      · simp
      · intro k _ hki
        have hn : i ≠ k.1 := fun h => hki (Subtype.ext h.symm)
        simp [hn]
      · simp
    · apply Finset.sum_eq_zero
      intro k _
      have hn : i ≠ k.1 := fun h' => h (h' ▸ k.2)
      simp [hn]
  have hP (j : G) (x : EuclideanSpace ℂ (n j)) : P j (emb j x)=x := by
    ext t
    change P j (emb j x) t=x t
    rw [P_eq,c_emb,dif_pos t.2]
  have crossP (j k : G) (hjk : j≠k) (x : EuclideanSpace ℂ (n k)) : P j (emb k x)=0 := by
    ext t
    change P j (emb k x) t=0
    rw [P_eq,c_emb,dif_neg (t.2.trans_ne hjk)]
  have o_e (u : U) (i : I) : C u (ez i)=μ i u • v i := by
    change C u ((sz i)⁻¹ • D.column i.1)=_
    rw [map_smul,show C u (D.column i.1)=l i u • v i from D.actual_pure u i.1,smul_smul]
    rfl
  let J (j : G) : EuclideanSpace ℂ (n j) →ₗᵢ[ℂ] E :=
    { (C u₀).comp (emb j) with
      norm_map' := fun x => by
        change ‖C u₀ (emb j x)‖=‖x‖
        rw [emb_eq,map_sum]
        simp_rw [map_smul,o_e,hμ,one_smul]
        have hnE := squared_norm_orthogonal_finite_sum (fun t : n j => v t.1)
          (fun s t hst => D.gram_orthogonal _ _ (fun hm => hst (Subtype.ext (Subtype.ext hm)))) (fun t => x t)
        have hh : ‖∑ t : n j, x t • v t.1‖^2=‖x‖^2 := by
          rw [hnE,PiLp.norm_sq_eq_of_L2]
          have hu (i : n j) : ‖v i.1‖=1 := D.unit_gram _
          simp only [hu,one_pow,mul_one,Complex.sq_norm]
        nlinarith [norm_nonneg (∑ t : n j, x t • v t.1),norm_nonneg x] }
  have hOld (u : U) (j : G) (x : EuclideanSpace ℂ (n j)) :
      C u (emb j x)=j.1 u • J j x := by
    have hj : J j x=C u₀ (emb j x) := rfl
    rw [hj,emb_eq,map_sum,map_sum,Finset.smul_sum]
    simp_rw [map_smul,o_e,hμ,one_smul]
    apply Finset.sum_congr rfl
    intro t _
    have hh : μ t.1=j.1 := congrArg Subtype.val t.2
    rw [hh,smul_smul,smul_smul,mul_comm]
  have h1 (j : G) : j.1 u₀=1 := by
    obtain ⟨i,hi⟩ := j.2
    rw [←hi,hμ]
  have extW (j : G) : j.1 ∉ (LinearMap.ker f).dualAnnihilator := by
    obtain ⟨i,hi⟩ := j.2
    rw [←hi]
    intro h
    exact i.2 (((LinearMap.ker f).dualAnnihilator.smul_mem_iff
      (inv_ne_zero (hval i))).mp h)
  have distinct (i j : G) (hij : i≠j) : ¬∃ c : ℂ, i.1=c • j.1 := by
    rintro ⟨c,hc⟩
    have hce := congrArg (fun f : U →ₗ[ℂ] ℂ => f u₀) hc
    change i.1 u₀=c*j.1 u₀ at hce
    rw [h1,h1,mul_one] at hce
    exact hij (Subtype.ext (by simpa [←hce] using hc))

  let rem : B→ₗ[ℂ] B := LinearMap.id-∑ j,(emb j).comp (P j)
  have remEval (b : B) : rem b=b-∑ j,emb j (P j b) := by
    simp [rem,LinearMap.sum_apply]
  have hsplit (b : B) : b=rem b+∑ j,emb j (P j b) := by rw [remEval,sub_add_cancel]
  have hCalc (b : B) : (∑ j,emb j (P j b))=∑ i : I,D.coord i.1 b • D.column i.1 := by
    simp_rw [emb_eq,P_eq]
    rw [←Fintype.sum_sigma']
    have H := Equiv.sum_comp (Equiv.sigmaFiberEquiv tag) (fun i => coord i b • ez i)
    rw [show (∑ x : Σ j,n j,coord x.2.1 b • ez x.2.1)=_ from H]
    apply Finset.sum_congr rfl
    intro i _
    change (sz i * D.coord i.1 b) • ((sz i)⁻¹ • D.column i.1)=_
    rw [smul_smul,mul_right_comm,mul_inv_cancel₀ (hval i),one_mul]
  have inner (u : U) (hu : f u=0) (b : B) : C u (rem b)=0 := by
    rw [remEval,hCalc,map_sub,map_sum]
    simp_rw [map_smul]
    have hex : C u b=C u (D.project b)+∑ i,D.coord i b • C u (D.column i) := D.actual_expansion u b
    rw [hex,core u hu,zero_add]
    let e := Equiv.sumCompl (fun i : D.index => D.func i∉W)
    have hh := Equiv.sum_comp e (fun i => D.coord i b • C u (D.column i))
    rw [Fintype.sum_sum_type] at hh
    rw [←hh]
    have H0 (i : {i : D.index // ¬ D.func i∉W}) : C u (D.column i.1)=0 := by
      have hi : D.func i.1∈W := Classical.not_not.mp i.2
      have hzero : D.func i.1 u=0 :=
        (Submodule.mem_dualAnnihilator (D.func i.1)).mp hi u (LinearMap.mem_ker.mpr hu)
      change ((C.comp U.subtype) u) (D.column i.1)=0
      rw [D.actual_pure,hzero,zero_smul]
    simp [e,H0]
    exact sub_self _
  refine ⟨G,inferInstance,(fun j=>j.1),n,inferInstance,inferInstance,inferInstance,emb,P,J,rem,
    extW,distinct,hP,crossP,hOld,hsplit,inner,?_,?_,?_⟩
  · intro b
    rw [remEval,hCalc]
    congr 1
    apply actual_finite_sum_is_independent_of_index_instance
  · intro j b
    ext t
    change coord t b=0
    simp [coord,D.coord_retained]
  · intro i hi j
    ext t
    change coord t (D.column i)=0
    have ne : (t.1.1 : D.index)≠i := fun z=>t.1.2 (z.symm ▸ hi)
    simp [coord,D.coord_column,ne]

#print axioms actual_pure_packet_exports_external_geometry
end PPTRank
