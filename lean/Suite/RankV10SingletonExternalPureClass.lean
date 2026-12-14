import Suite.RankExternalIsolation
import Suite.RankV10ZeroSurplusActualProductBasis
import Suite.RankCompression
import Suite.RankV10AbstractGramCone
import Suite.RankV10PrimedAntilinear
import Mathlib.LinearAlgebra.Projection

namespace PPTRank
open scoped Matrix ComplexOrder InnerProductSpace
set_option maxHeartbeats 1300000

/-- A singleton proportionality class of genuine old pure columns
is a matched rank-one PPT summand, not a merely formal normal block. -/
theorem old_pure_singleton_class_gives_matched_unit_rows
    {A B E E' I : Type} [Fintype I]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C₀ a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (Q : Submodule ℂ B) (hQ : IsCompl Q (zeroFiber C₀ U))
    (e : Basis I ℂ Q) (l : I → U →ₗ[ℂ] ℂ) (v : I → E)
    (old : ∀ (u : U) i, C₀ u (e i) = l i u • v i)
    (i : I) (hl : l i ≠ 0) (hv : inner (𝕜:=ℂ) (v i) (v i)=1)
    (single : ∀ j, j ≠ i → ¬∃ c : ℂ, l i = c • l j) :
    ∃ (w : E') (α : A →ₗ[ℂ] ℂ) (β : B →ₗ[ℂ] ℂ),
      inner (𝕜:=ℂ) w w=1 ∧ α ≠ 0 ∧ β ≠ 0 ∧
      (∀ a b, inner (𝕜:=ℂ) (v i) (C₀ a b)=α a*β b) ∧
      (∀ a b, inner (𝕜:=ℂ) w (Cp a b)=star (α a)*β b) := by
  classical
  obtain ⟨cs,cm⟩ := primed_sub_and_conj_smul_of_crossgram C₀ (fun a b => Cp a b) g
  have hex : ∃ u : U, l i u ≠ 0 := by
    by_contra! H
    exact hl (LinearMap.ext fun u => H u)
  obtain ⟨u₀,hu₀⟩ := hex
  let u := (l i u₀)⁻¹ • u₀
  have hu : l i u=1 := by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hu₀]
  let z : B := e i
  let w := Cp u z
  have hw : inner (𝕜:=ℂ) w w=1 := by
    have H := g u u z z
    change inner (𝕜:=ℂ) w w = inner (𝕜:=ℂ) (C₀ u (e i)) (C₀ u (e i)) at H
    rwa [old,hu,one_smul,hv] at H
  have oldp (x : U) : Cp x z = star (l i x) • w := by
    let a := x-l i x • u
    have ha : C₀ a z=0 := by
      change C₀ a (e i)=0
      rw [old,map_sub,map_smul,smul_eq_mul,hu,mul_one,sub_self,zero_smul]
    have hp := (paired_zeros g (a:A) z).mp ha
    change Cp ((x:A)-l i x • (u:A)) z=0 at hp
    rw [cs,cm,sub_eq_zero] at hp
    exact hp
  let α : A →ₗ[ℂ] ℂ := (innerSL ℂ (v i)).toLinearMap.comp (C₀.flip z)
  let P := Q.linearProjOfIsCompl (zeroFiber C₀ U) hQ
  let β : B →ₗ[ℂ] ℂ := (e.coord i).comp P
  have hα : α u=1 := by
    change inner (𝕜:=ℂ) (v i) (C₀ u (e i))=1
    rw [old,hu,one_smul,hv]
  have hβ : β z=1 := by
    change e.coord i (P (e i : B))=1
    rw [Q.linearProjOfIsCompl_apply_left _ (e i)]
    simp [Basis.coord_apply]
  have hon (h : A) : inner (𝕜:=ℂ) w (Cp h z)=star (α h) := by
    have H := g h u z z
    change inner (𝕜:=ℂ) (Cp h z) w = inner (𝕜:=ℂ) (C₀ u (e i)) (C₀ h z) at H
    rw [old,hu,one_smul] at H
    rw [←inner_conj_symm,H]
    rfl
  have hoff (h : A) (j : I) (hj : j ≠ i) :
      inner (𝕜:=ℂ) (v i) (C₀ h (e j))=0 ∧ inner (𝕜:=ℂ) w (Cp h (e j))=0 := by
    have he : l i ∉ Submodule.span ℂ (Set.range (fun _ : Unit => l j)) := by
      intro h
      have hr : Set.range (fun _ : Unit => l j) = {l j} := by simp
      rw [hr] at h
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
      exact single j hj ⟨c,hc.symm⟩
    obtain ⟨a,hai,haj⟩ := normalized_external_input (l i) (fun _ : Unit => l j) he
    have hzero : C₀ a (e j)=0 := by rw [old,haj (),zero_smul]
    have hpzero : Cp a (e j)=0 := (paired_zeros g (a:A) (e j : B)).mp hzero
    have H := g h a z (e j : B)
    have H' := g h a (e j : B) z
    change inner (𝕜:=ℂ) (Cp h z) (Cp a (e j)) =
      inner (𝕜:=ℂ) (C₀ a (e i)) (C₀ h (e j)) at H
    rw [hpzero,inner_zero_right,old,hai,one_smul] at H
    change inner (𝕜:=ℂ) (Cp h (e j)) (Cp a z) =
      inner (𝕜:=ℂ) (C₀ a (e j)) (C₀ h z) at H'
    rw [oldp,hai,star_one,one_smul,hzero,inner_zero_left] at H'
    exact ⟨H.symm,by rw [←inner_conj_symm,H',map_zero]⟩
  have hV (h : A) (b : zeroFiber C₀ U) :
      inner (𝕜:=ℂ) (v i) (C₀ h b)=0 ∧ inner (𝕜:=ℂ) w (Cp h b)=0 := by
    have H := orthog_of_product_zero g (mem_zeroFiber.mp b.2 u u.2) h z
    change inner (𝕜:=ℂ) (C₀ u (e i)) (C₀ h b)=0 ∧ inner (𝕜:=ℂ) w (Cp h b)=0 at H
    rwa [old,hu,one_smul] at H
  have hQ1 (h : A) : (((innerSL ℂ (v i)).toLinearMap.comp (C₀ h)).comp Q.subtype) =
      α h • e.coord i := by
    apply e.ext
    intro j
    change inner (𝕜:=ℂ) (v i) (C₀ h (e j)) = α h*e.coord i (e j)
    by_cases hj : j=i
    · subst j
      simp [α,z,Basis.coord_apply]
    · rw [(hoff h j hj).1]
      simp [Basis.coord_apply,Finsupp.single_apply,hj,Ne.symm hj]
  have hQ2 (h : A) : (((innerSL ℂ w).toLinearMap.comp (Cp h)).comp Q.subtype) =
      star (α h) • e.coord i := by
    apply e.ext
    intro j
    change inner (𝕜:=ℂ) w (Cp h (e j)) = star (α h)*e.coord i (e j)
    by_cases hj : j=i
    · subst j
      simpa [z,Basis.coord_apply] using hon h
    · rw [(hoff h j hj).2]
      simp [Basis.coord_apply,Finsupp.single_apply,hj,Ne.symm hj]
  refine ⟨w,α,β,hw,fun he => zero_ne_one (by simpa only [he,LinearMap.zero_apply] using hα),
    fun he => zero_ne_one (by simpa only [he,LinearMap.zero_apply] using hβ),?_,?_⟩
  · intro a b
    have H := DFunLike.congr_fun (hQ1 a) (P b)
    have hb : (P b : B) + ((zeroFiber C₀ U).linearProjOfIsCompl Q hQ.symm b : B)=b :=
      Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hQ b
    conv_lhs => rw [←hb,map_add,inner_add_right,(hV a _).1,add_zero]
    exact H
  · intro a b
    have H := DFunLike.congr_fun (hQ2 a) (P b)
    have hb : (P b : B) + ((zeroFiber C₀ U).linearProjOfIsCompl Q hQ.symm b : B)=b :=
      Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hQ b
    conv_lhs => rw [←hb,map_add,inner_add_right,(hV a _).2,add_zero]
    exact H

#print axioms old_pure_singleton_class_gives_matched_unit_rows

/-- The singleton class is impossible in the original literal
extreme PPT operator of matrix rank greater than one. -/
theorem literal_extreme_ppt_excludes_singleton_old_pure_class
    {A B E E' I I₀ J₀ : Type} [Fintype I] [Fintype I₀] [Fintype J₀]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C₀ a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (Q : Submodule ℂ B) (hQ : IsCompl Q (zeroFiber C₀ U))
    (e : Basis I ℂ Q) (l : I → U →ₗ[ℂ] ℂ) (v : I → E)
    (old : ∀ (u : U) i, C₀ u (e i) = l i u • v i)
    (i : I) (hl : l i ≠ 0) (hv : inner (𝕜:=ℂ) (v i) (v i)=1)
    (single : ∀ j, j ≠ i → ¬∃ c : ℂ, l i = c • l j)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (M : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hM : M=actualGramMatrix (fun p : I₀×J₀ => C₀ (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=M → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • M)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin)) : False := by
  classical
  obtain ⟨w,α,β,hw,ha,hb,ro,rp⟩ :=
    old_pure_singleton_class_gives_matched_unit_rows C₀ Cp g U Q hQ e l v old i hl hv single
  obtain ⟨ii,hai⟩ : ∃ ii, α (a ii) ≠ 0 := by
    by_contra! H
    exact ha (a.ext fun i => by simpa only [LinearMap.zero_apply] using H i)
  obtain ⟨jj,hbj⟩ : ∃ jj, β (b jj) ≠ 0 := by
    by_contra! H
    exact hb (b.ext fun j => by simpa only [LinearMap.zero_apply] using H j)
  have nr (q : I₀ → ℂ) (r : J₀ → ℂ) (c : ℂ) : M ≠ c • productRowGram q r := by
    intro H
    rw [H] at hRank
    exact (not_lt_of_ge hRank) ((scalar_productRowGram_rank_le_one q r c).trans_lt (by decide))
  let C : I₀ → J₀ → E := fun i j => C₀ (a i) (b j)
  let C' : I₀ → J₀ → E' := fun i j => Cp (a i) (b j)
  have gg : CrossGram C C' := fun i x j y => g (a i) (a x) (b j) (b y)
  exact extreme_nonproduct_excludes_abstract_matched_rows C C' gg M hM extreme nr (v i) w
    (fun i => α (a i)) (fun j => β (b j)) (fun i j => ro (a i) (b j))
    (fun i j => rp (a i) (b j)) ⟨ii,jj,mul_ne_zero hai hbj⟩
    (matched_product_row_split gg _ _ hv hw _ _ (fun i j => ro (a i) (b j)) (fun i j => rp (a i) (b j)))

#print axioms literal_extreme_ppt_excludes_singleton_old_pure_class

/-- A zero-surplus old compression with at most two actual second
directions and at least two actual first directions forces a
singleton external class, contradicting literal extreme PPT rank ≥2. -/
theorem literal_extreme_excludes_zero_surplus_old_two_second_dimensions
    {A B E E' I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C₀ a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C₀ a b=0) → a=0)
    (U : Submodule ℂ A) (hU : 2 ≤ Module.finrank ℂ U)
    (hSmall : localRankB C₀ U ≤ 2) (hSurp : surplus C₀ U=0)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (M : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hM : M=actualGramMatrix (fun p : I₀×J₀ => C₀ (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=M → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • M)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin)) : False := by
  classical
  let V := zeroFiber C₀ U
  obtain ⟨Q,hQ⟩ := Submodule.exists_isCompl V
  have hQV := hQ.symm
  have hQdim : Module.finrank ℂ Q = localRankB C₀ U := by
    have H := Submodule.finrank_add_eq_of_isCompl hQ
    change Module.finrank ℂ V+Module.finrank ℂ Q=Module.finrank ℂ B at H
    change Module.finrank ℂ Q=Module.finrank ℂ B-Module.finrank ℂ V
    omega
  let P := Q.linearProjOfIsCompl V hQV
  let R := V.linearProjOfIsCompl Q hQ
  have heq (y : B) : (P y:B)+(R y:B)=y :=
    Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hQV y
  let D : U →ₗ[ℂ] Q →ₗ[ℂ] E := (LinearMap.domRestrict' Q).comp (C₀.comp U.subtype)
  let Dp (x : U) (y : Q) : E' := Cp x y
  have dg : CrossGram (fun x y => D x y) Dp := fun x z y w => g x z y w
  have hfull (y : Q) (hy : ∀ x, D x y=0) : y=0 := by
    have hyV : (y:B) ∈ V := mem_zeroFiber.mpr fun x hx => hy ⟨x,hx⟩
    exact Subtype.ext (Submodule.disjoint_def.mp hQV.disjoint _ y.2 hyV)
  have hImage : gramSpan D ⊤ ⊤=gramSpan C₀ U ⊤ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,_,y,_,rfl⟩
      exact Submodule.subset_span ⟨x,x.2,y,Submodule.mem_top,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,_,rfl⟩
      have hz : C₀ x (R y)=0 := mem_zeroFiber.mp (R y).2 x hx
      rw [←heq y,map_add,hz,add_zero]
      exact Submodule.subset_span ⟨⟨x,hx⟩,Submodule.mem_top,P y,Submodule.mem_top,rfl⟩
  have hDim : Module.finrank ℂ (gramSpan D ⊤ ⊤)=Module.finrank ℂ Q := by
    rw [hImage,hQdim]
    have hl := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram C₀ _ g) U
    unfold surplus at hSurp
    omega
  obtain ⟨e,v,l,hON,hl,hOld⟩ :=
    full_second_rank_equality_has_actual_orthonormal_product_basis D Dp dg hfull hDim
  let n := Module.finrank ℂ Q
  have hOld' (u : U) (j : Fin n) : C₀ u (e j)=l j u • v j := hOld j u
  have hkill (u : U) (hu : ∀ j : Fin n, l j u=0) : u=0 := by
    have hD : (C₀ u).domRestrict Q = 0 := e.ext fun j => by
      change C₀ u (e j)=0
      rw [hOld',hu,zero_smul]
    apply Subtype.ext
    apply fullA
    intro y
    have Hy : C₀ u (P y)=0 := DFunLike.congr_fun hD (P y)
    have Hz : C₀ u (R y)=0 := mem_zeroFiber.mp (R y).2 u u.2
    rw [←heq y,map_add,Hy,Hz,zero_add]
  let L : U →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi l
  have hInj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun u hu =>
    hkill u (fun j => congrFun hu j)
  have hd := (LinearMap.finrank_range_of_inj hInj).symm.trans_le (Submodule.finrank_le (LinearMap.range L))
  have hd' : Module.finrank ℂ U ≤ n := by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hd
  have hn : n=2 := by
    have h2 : n ≤ 2 := hQdim.trans_le hSmall
    omega
  let i : Fin n := ⟨0,by omega⟩
  have hSingle (j : Fin n) (hj : j ≠ i) : ¬∃ c : ℂ, l i=c • l j := by
    rintro ⟨c,hc⟩
    have hjInj : Function.Injective (l j) :=
      (injective_iff_map_eq_zero _).mpr fun u hu => by
        apply hkill u
        intro k
        have hk : k=i ∨ k=j := by
          have hj0 : (j:ℕ)≠0 := fun h => hj (Fin.ext h)
          have hkl := k.isLt
          have hjl := j.isLt
          by_cases H : (k:ℕ)=0
          · exact Or.inl (Fin.ext H)
          · exact Or.inr (Fin.ext (by omega))
        rcases hk with rfl|rfl
        · rw [hc,LinearMap.smul_apply,smul_eq_mul,hu,mul_zero]
        · exact hu
    have H := (LinearMap.finrank_range_of_inj hjInj).symm.trans_le (Submodule.finrank_le (LinearMap.range (l j)))
    have H' : Module.finrank ℂ U ≤ 1 := by simpa using H
    omega
  have hui : inner (𝕜:=ℂ) (v i) (v i)=1 := by
    rw [inner_self_eq_norm_sq_to_K,hON.norm_eq_one]
    norm_num
  exact literal_extreme_ppt_excludes_singleton_old_pure_class
    C₀ Cp g U Q hQV e l v hOld' i (hl i) hui hSingle a b M hM extreme hRank

#print axioms literal_extreme_excludes_zero_surplus_old_two_second_dimensions

/-- If every proportionality class has a distinct partner and the
functionals separate the old first vectors, there must be at least
twice as many old pure second coordinates as old first dimensions. -/
theorem nonsingleton_pure_functional_classes_twice_dimension
    {U I : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Fintype I]
    (l : I → U →ₗ[ℂ] ℂ) (hn : ∀ i, l i ≠ 0)
    (separates : ∀ u, (∀ i, l i u=0) → u=0)
    (partner : ∀ i, ∃ j, j ≠ i ∧ ∃ c : ℂ, l i=c • l j) :
    2*Module.finrank ℂ U ≤ Fintype.card I := by
  classical
  let line (i : I) := Submodule.span ℂ ({l i} : Set (U →ₗ[ℂ] ℂ))
  let Cl := Set.range line
  letI : Fintype Cl := Fintype.ofFinite Cl
  let tag (i : I) : Cl := ⟨line i,⟨i,rfl⟩⟩
  have hit (k : Cl) : ∃ i, tag i=k := by
    obtain ⟨i,hi⟩ := k.2
    exact ⟨i,Subtype.ext hi⟩
  choose rep hrep using hit
  have hpair (k : Cl) : ∃ j, j ≠ rep k ∧ tag j=k := by
    obtain ⟨j,hj,c,hc⟩ := partner (rep k)
    have hc0 : c ≠ 0 := fun H => hn _ (by rw [hc,H,zero_smul])
    refine ⟨j,hj,(Subtype.ext ?_).trans (hrep k)⟩
    change line j=line (rep k)
    symm
    dsimp only [line]
    rw [hc,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc0)]
  choose mate hmate htag using hpair
  let F (p : Cl × Fin 2) : I := if p.2=0 then rep p.1 else mate p.1
  have htagF (p : Cl × Fin 2) : tag (F p)=p.1 := by
    dsimp only [F]
    split <;> simp [hrep,htag]
  have hinj : Function.Injective F := by
    rintro ⟨p,i⟩ ⟨q,j⟩ H
    have hpq := congrArg tag H
    rw [htagF,htagF] at hpq
    change p=q at hpq
    subst q
    have hii : i=j := by
      fin_cases i <;> fin_cases j <;> simp [F] at H ⊢
      · exact False.elim (hmate p H.symm)
      · exact False.elim (hmate p H)
    exact Prod.ext rfl hii
  have hc := Fintype.card_le_of_injective F hinj
  rw [Fintype.card_prod,Fintype.card_fin] at hc
  let L : U →ₗ[ℂ] (Cl → ℂ) := LinearMap.pi (fun k => l (rep k))
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun u H => by
    apply separates u
    intro i
    have ht : line (rep (tag i))=line i := congrArg Subtype.val (hrep (tag i))
    have hmem : l i ∈ line (rep (tag i)) := ht.symm ▸ Submodule.subset_span (by simp)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
    have H0 : l (rep (tag i)) u=0 := congrFun H (tag i)
    rw [←hc,LinearMap.smul_apply,smul_eq_mul,H0,mul_zero]
  have hd := (LinearMap.finrank_range_of_inj hL).symm.trans_le (Submodule.finrank_le (LinearMap.range L))
  have hr : Module.finrank ℂ U ≤ Fintype.card Cl := by
    simpa only [Module.finrank_fintype_fun_eq_card] using hd
  omega

#print axioms nonsingleton_pure_functional_classes_twice_dimension

/-- A zero-surplus old compression with at most two actual second
directions and at least two actual first directions forces a
singleton external class, contradicting literal extreme PPT rank ≥2. -/
theorem literal_extreme_zero_surplus_old_second_dimension_at_least_twice_first
    {A B E E' I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C₀ a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C₀ a b=0) → a=0)
    (U : Submodule ℂ A) (hSurp : surplus C₀ U=0)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (M : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hM : M=actualGramMatrix (fun p : I₀×J₀ => C₀ (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=M → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • M)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin)) :
    2*Module.finrank ℂ U ≤ localRankB C₀ U := by
  classical
  let V := zeroFiber C₀ U
  obtain ⟨Q,hQ⟩ := Submodule.exists_isCompl V
  have hQV := hQ.symm
  have hQdim : Module.finrank ℂ Q = localRankB C₀ U := by
    have H := Submodule.finrank_add_eq_of_isCompl hQ
    change Module.finrank ℂ V+Module.finrank ℂ Q=Module.finrank ℂ B at H
    change Module.finrank ℂ Q=Module.finrank ℂ B-Module.finrank ℂ V
    omega
  let P := Q.linearProjOfIsCompl V hQV
  let R := V.linearProjOfIsCompl Q hQ
  have heq (y : B) : (P y:B)+(R y:B)=y :=
    Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hQV y
  let D : U →ₗ[ℂ] Q →ₗ[ℂ] E := (LinearMap.domRestrict' Q).comp (C₀.comp U.subtype)
  let Dp (x : U) (y : Q) : E' := Cp x y
  have dg : CrossGram (fun x y => D x y) Dp := fun x z y w => g x z y w
  have hfull (y : Q) (hy : ∀ x, D x y=0) : y=0 := by
    have hyV : (y:B) ∈ V := mem_zeroFiber.mpr fun x hx => hy ⟨x,hx⟩
    exact Subtype.ext (Submodule.disjoint_def.mp hQV.disjoint _ y.2 hyV)
  have hImage : gramSpan D ⊤ ⊤=gramSpan C₀ U ⊤ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,_,y,_,rfl⟩
      exact Submodule.subset_span ⟨x,x.2,y,Submodule.mem_top,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,_,rfl⟩
      have hz : C₀ x (R y)=0 := mem_zeroFiber.mp (R y).2 x hx
      rw [←heq y,map_add,hz,add_zero]
      exact Submodule.subset_span ⟨⟨x,hx⟩,Submodule.mem_top,P y,Submodule.mem_top,rfl⟩
  have hDim : Module.finrank ℂ (gramSpan D ⊤ ⊤)=Module.finrank ℂ Q := by
    rw [hImage,hQdim]
    have hl := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram C₀ _ g) U
    unfold surplus at hSurp
    omega
  obtain ⟨e,v,l,hON,hl,hOld⟩ :=
    full_second_rank_equality_has_actual_orthonormal_product_basis D Dp dg hfull hDim
  let n := Module.finrank ℂ Q
  have hOld' (u : U) (j : Fin n) : C₀ u (e j)=l j u • v j := hOld j u
  have hkill (u : U) (hu : ∀ j : Fin n, l j u=0) : u=0 := by
    have hD : (C₀ u).domRestrict Q = 0 := e.ext fun j => by
      change C₀ u (e j)=0
      rw [hOld',hu,zero_smul]
    apply Subtype.ext
    apply fullA
    intro y
    have Hy : C₀ u (P y)=0 := DFunLike.congr_fun hD (P y)
    have Hz : C₀ u (R y)=0 := mem_zeroFiber.mp (R y).2 u u.2
    rw [←heq y,map_add,Hy,Hz,zero_add]
  have hp (i : Fin n) : ∃ j : Fin n, j≠i ∧ ∃ c : ℂ, l i=c • l j := by
    by_contra H
    have hs (j : Fin n) (hj : j≠i) : ¬∃ c : ℂ, l i=c • l j :=
      fun h => H ⟨j,hj,h⟩
    have hui : inner (𝕜:=ℂ) (v i) (v i)=1 := by
      rw [inner_self_eq_norm_sq_to_K,hON.norm_eq_one]
      norm_num
    exact literal_extreme_ppt_excludes_singleton_old_pure_class
      C₀ Cp g U Q hQV e l v hOld' i (hl i) hui hs a b M hM extreme hRank
  have h := nonsingleton_pure_functional_classes_twice_dimension l hl hkill hp
  rw [Fintype.card_fin] at h
  exact h.trans_eq hQdim

#print axioms literal_extreme_zero_surplus_old_second_dimension_at_least_twice_first

/-- Literal extreme PPT cannot have rank equal to its positive full
second local rank unless it is a scalar product projector. This uses a
matched actual rank-one slice, not a low-rank classification. -/
theorem literal_extreme_rank_ge_two_has_no_rank_one_second_slice
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C₀ a b) Cp)
    (fullB : ∀ b, (∀ a, C₀ a b=0) → b=0)
    (b₀ : B) (hb₀ : b₀≠0)
    (hrank : Module.finrank ℂ (LinearMap.range (C₀.flip b₀))=1)
    (e : Basis I ℂ A) (f : Basis J ℂ B)
    (M : Matrix (I×J) (I×J) ℂ)
    (hM : M=actualGramMatrix (fun p : I×J => C₀ (e p.1) (f p.2)))
    (extreme : ∀ Y Z, Y+Z=M → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • M)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin)) :
    False := by
  classical
  have nonproduct (q : I → ℂ) (r : J → ℂ) (c : ℂ) : M ≠ c • productRowGram q r := by
    intro H
    rw [H] at hRank
    exact (not_lt_of_ge hRank) ((scalar_productRowGram_rank_le_one q r c).trans_lt (by decide))
  let T := C₀.flip b₀
  have hA : ∃ a : A, T a ≠ 0 := by
    by_contra! h
    exact hb₀ (fullB b₀ h)
  obtain ⟨a₀,ha₀⟩ := hA
  let v := T a₀
  have hv : v ≠ 0 := ha₀
  let v₀ : LinearMap.range T := ⟨v,⟨a₀,rfl⟩⟩
  have hv₀ : v₀ ≠ 0 := fun h => hv (congrArg Subtype.val h)
  have hv' (a : A) : ∃ c : ℂ, c • v=T a := by
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mp hrank
      (⟨T a,⟨a,rfl⟩⟩ : LinearMap.range T)
    exact ⟨c,congrArg Subtype.val hc⟩
  let l : A →ₗ[ℂ] ℂ := (inner (𝕜:=ℂ) v v)⁻¹ • ((innerSL ℂ v).toLinearMap.comp T)
  have hvv : inner (𝕜:=ℂ) v v ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
  have hl₀ : l a₀=1 := by change (inner (𝕜:=ℂ) v v)⁻¹*inner (𝕜:=ℂ) v v=1; exact inv_mul_cancel₀ hvv
  have hrow (a : A) : C₀ a b₀=l a • C₀ a₀ b₀ := by
    obtain ⟨c,hc⟩ := hv' a
    have heq : l a=c := by
      change (inner (𝕜:=ℂ) v v)⁻¹ * inner (𝕜:=ℂ) v (T a)=c
      rw [←hc,inner_smul_right,mul_comm c,←mul_assoc,inv_mul_cancel₀ hvv,one_mul]
    change T a=l a • v
    rw [heq,hc]
  obtain ⟨cs,cm⟩ := primed_sub_and_conj_smul_of_crossgram C₀ Cp g
  obtain ⟨u,up,r,hu,hup,hr,ro,rp,res⟩ :=
    rank_one_second_slice_gives_matched_product_rows C₀ Cp g cs cm a₀ b₀ l hl₀ hv hrow
  let rr : B →ₗ[ℂ] ℂ := (innerSL ℂ u).toLinearMap.comp (C₀ a₀)
  have hrr (b : B) : rr b = r b := by
    change inner (𝕜:=ℂ) u (C₀ a₀ b)=r b
    rw [ro,hl₀,one_mul]
  have hI : ∃ i, l (e i) ≠ 0 := by
    by_contra! h
    have h0 : l=0 := e.ext fun i => by simpa only [LinearMap.zero_apply] using h i
    exact zero_ne_one (by simpa only [h0,LinearMap.zero_apply] using hl₀)
  have hJ : ∃ j, r (f j) ≠ 0 := by
    by_contra! h
    have h0 : rr=0 := f.ext fun j => by simpa only [hrr,LinearMap.zero_apply] using h j
    exact hr (by simpa only [hrr,LinearMap.zero_apply] using DFunLike.congr_fun h0 b₀)
  obtain ⟨i,hi⟩ := hI
  obtain ⟨j,hj⟩ := hJ
  exact extreme_nonproduct_excludes_abstract_matched_rows
    (fun i j => C₀ (e i) (f j)) (fun i j => Cp (e i) (f j))
    (fun i z j w => g (e i) (e z) (f j) (f w)) M hM extreme nonproduct
    u up (fun i => l (e i)) (fun j => r (f j)) (fun i j => ro (e i) (f j)) (fun i j => rp (e i) (f j))
    ⟨i,j,mul_ne_zero hi hj⟩ (fun i z j w => res (e i) (e z) (f j) (f w))

#print axioms literal_extreme_rank_ge_two_has_no_rank_one_second_slice

end PPTRank
