import Suite.RankV10ActualCriticalCrossedGramSpanning
import Suite.RankV10SourceSpanningNoMatchedProduct
import Suite.RankV10ActualOneSidedExtensionProjectedPairing
namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators Classical
set_option maxHeartbeats 5300000
/-- The actual last five-row chart in the b*=2 regime: the critical
crossed two-column theorem supplies spanning automatically. The only
retained geometric premise is the source local scalar projection
on each genuine maximal first zero fiber. -/
theorem source_last_five_arbitrary_selected_critical_fiber_excludes_no_matched_product
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b,C a b=0) → a=0)
    (hA : Module.finrank ℂ A=5) (hE : Module.finrank ℂ E=Module.finrank ℂ B+2)
    (u : A) (hu : u≠0)
    (hB : 0<Module.finrank ℂ (LinearMap.ker (C u)))
    (max : ∀ y : B,y≠0→Module.finrank ℂ (LinearMap.ker (C.flip y))≤2)
    (W : Submodule ℂ A) (hW : IsCompl (Submodule.span ℂ {u}) W)
    (fullW : ∀ z : W, (∀ b : LinearMap.ker (C u), C z b=0) → z=0)
    (scalar : ∀ (z : W) (y : LinearMap.ker (C u)), y≠0 → C z y=0 →
      ∃ c : ℂ, ∀ b, (LinearMap.range (C u)).orthogonalProjectionFn (C z b)=c • C u b)
    (noRow : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b)) :
    False := by
  classical
  let K := LinearMap.ker (C u)
  let S := (LinearMap.range (C u))ᗮ
  let Sp := (LinearMap.range (Cp u))ᗮ
  have hS (z : W) (y : K) : C z y∈S := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    exact (orthog_of_product_zero g (show C u y=0 from y.2) z v).1
  have hSp (z : W) (y : K) : Cp z y∈Sp := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    exact (orthog_of_product_zero g (show C u y=0 from y.2) z v).2
  obtain ⟨F,Fp,_,_,gF,old,_,_⟩ := actual_one_sided_extension_projected_pairing C Cp g W K S Sp hS hSp u
  have fullF (z : W) (h : ∀ y,F z y=0) : z=0 := by
    apply fullW z
    intro y
    rw [←(old z y).1,h,Submodule.coe_zero]
  have hw : Module.finrank ℂ W=4 := by
    have H := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_singleton (K:=ℂ) hu,hA] at H
    omega
  have hs : Module.finrank ℂ S+2=Module.finrank ℂ W+Module.finrank ℂ K := by
    have H := (LinearMap.range (C u)).finrank_add_finrank_orthogonal
    have G := LinearMap.finrank_range_add_finrank_ker (C u)
    change Module.finrank ℂ (LinearMap.range (C u))+Module.finrank ℂ S=Module.finrank ℂ E at H
    change Module.finrank ℂ (LinearMap.range (C u))+Module.finrank ℂ K=Module.finrank ℂ B at G
    omega
  have hMaxF (y : K) (hy : y≠0) : Module.finrank ℂ (LinearMap.ker (F.flip y))≤1 := by
    let L := LinearMap.ker (F.flip y)
    let V := LinearMap.ker (C.flip (y:B))
    let J : L→ₗ[ℂ] A := W.subtype.comp L.subtype
    have hSub : LinearMap.range J≤V := by
      rintro _ ⟨z,rfl⟩
      have h : F (z.1:W) y=0 := z.2
      change C (z.1:W) y=0
      rw [←(old z.1 y).1,h,Submodule.coe_zero]
    have hNe : LinearMap.range J≠V := by
      intro he
      obtain ⟨z,hz⟩ : u∈LinearMap.range J := he ▸ (show u∈V from y.2)
      have huW : u∈W := hz ▸ (z.1:W).2
      exact hu ((Submodule.disjoint_def.mp hW.disjoint) _
        (Submodule.subset_span (show u∈({u}:Set A) from rfl)) huW)
    have hLt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hSub hNe)
    have hJ : Function.Injective J := fun x z h => Subtype.ext (Subtype.ext h)
    rw [LinearMap.finrank_range_of_inj hJ] at hLt
    have hBound : Module.finrank ℂ V≤2 := max y (fun h => hy (Subtype.ext h))
    change Module.finrank ℂ L≤1
    omega
  have hspan := actual_critical_crossed_gram_first_zero_directions_span
    F (fun z y => Fp z y) gF fullF hMaxF hB hs
  let T := {y : K // y≠0}
  let Z := Σ y : T, LinearMap.ker (F.flip y.1)
  let x : Unit⊕Z→A := Sum.elim (fun _ => u) (fun p => ((p.2:W):A))
  let H := Submodule.span ℂ (Set.range x)
  have hLeft : Submodule.span ℂ {u}≤H := by
    apply Submodule.span_le.mpr
    rintro z rfl
    exact Submodule.subset_span ⟨Sum.inl (),rfl⟩
  have hWsub : W≤H := by
    intro z hz
    have Hle : Submodule.span ℂ {z : W | ∃ y : K,y≠0 ∧ F z y=0}≤H.comap W.subtype := by
      apply Submodule.span_le.mpr
      rintro v ⟨y,hy,hv⟩
      exact Submodule.subset_span ⟨Sum.inr ⟨⟨y,hy⟩,⟨v,hv⟩⟩,rfl⟩
    rw [hspan] at Hle
    exact Hle (show (⟨z,hz⟩:W)∈⊤ from Submodule.mem_top)
  have hFull : H=⊤ := top_unique (hW.sup_eq_top ▸ sup_le hLeft hWsub)
  have hScalar (i : Unit⊕Z) : ∃ c : ℂ, ∀ b,
      (LinearMap.range (C u)).orthogonalProjectionFn (C (x i) b)=c • C u b := by
    cases i with
    | inl i =>
      refine ⟨1,fun b => ?_⟩
      rw [one_smul]
      exact Submodule.orthogonalProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ _)
    | inr z =>
      have H : F (z.2:W) (z.1.1:K)=0 := z.2.2
      have G : C (z.2:W) (z.1.1:K)=0 := by rw [←(old z.2 z.1.1).1,H,Submodule.coe_zero]
      exact scalar z.2 z.1.1 z.1.2 G
  exact source_spanning_scalar_first_projection_excludes_no_matched_product C Cp g fullA u hu x hFull hScalar noRow
#print axioms source_last_five_arbitrary_selected_critical_fiber_excludes_no_matched_product
end PPTRank
