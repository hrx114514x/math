import Suite.RankV10ArbitraryGroupedExternalCount
namespace PPTRank
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 2400000

theorem actual_old_external_geometry_supplies_primed_embeddings_and_generators
    {A B E E' ι : Type} [Fintype ι]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (U : Submodule ℂ A) (W : Submodule ℂ (U→ₗ[ℂ] ℂ))
    (l : ι→U→ₗ[ℂ] ℂ) (extW : ∀ i,l i∉W)
    (distinct : ∀ i j,i≠j→¬∃ c:ℂ,l i=c • l j)
    (n : ι→Type) [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)] [∀ i,Nonempty (n i)]
    (emb : ∀ i,EuclideanSpace ℂ (n i)→ₗ[ℂ] B)
    (P : ∀ i,B→ₗ[ℂ] EuclideanSpace ℂ (n i))
    (hP : ∀ i x,P i (emb i x)=x)
    (J : ∀ i,EuclideanSpace ℂ (n i)→ₗᵢ[ℂ] E)
    (old : ∀ (u : U) i x,C u (emb i x)=l i u • J i x)
    (rem : B→ₗ[ℂ] B)
    (split : ∀ y,y=rem y+∑ i,emb i (P i y))
    (innerColumns : ∀ u : U,(∀ w : W,w.1 u=0)→∀ y,C u (rem y)=0) :
    ∃ (Jp : ∀ i,EuclideanSpace ℂ (n i)→ₗᵢ[ℂ] E')
      (u₀ : ι→U) (K : ι→Type) (gen : ∀ i,K i→B),
      (∀ (u : U) i x,Cp u (emb i x)=star (l i u) • Jp i x) ∧
      (∀ i,l i (u₀ i)=1) ∧
      (∀ i b,b-emb i (P i b)∈Submodule.span ℂ (Set.range (gen i))) ∧
      (∀ i k,∃ u : U,l i u=1 ∧ C u (gen i k)=0) := by
  classical
  have uExt (i : ι) : ∃ u : U, l i u=1 ∧ ∀ w : W, w.1 u=0 := by
    apply normalized_external_input (l i) (fun w : W => w.1)
    intro h
    exact extW i (Submodule.span_le.mpr (fun x hx => by obtain ⟨w,hw⟩ := (show x ∈ Set.range (fun w : W => w.1) from hx); rw [←hw]; exact w.2) h)
  choose u₀ hu₀ hcore using uExt
  let K (i : ι) := B ⊕ (Σ j : {j : ι // j≠i}, EuclideanSpace ℂ (n j.1))
  let gen (i : ι) : K i → B := Sum.elim rem (fun p => emb p.1.1 p.2)
  have cover (i : ι) (y : B) : y-emb i (P i y) ∈ Submodule.span ℂ (Set.range (gen i)) := by
    have hsum : y-emb i (P i y)=rem y+∑ j ∈ Finset.univ.erase i, emb j (P j y) := by
      have H := Finset.sum_erase_add (s:=Finset.univ) (fun j => emb j (P j y)) (Finset.mem_univ i)
      nth_rewrite 1 [split y]
      rw [←H,←add_assoc,add_sub_cancel_right]
    rw [hsum]
    refine (Submodule.span ℂ (Set.range (gen i))).add_mem (Submodule.subset_span ⟨Sum.inl y,rfl⟩) ?_
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.subset_span ⟨Sum.inr ⟨⟨j,(Finset.mem_erase.mp hj).1⟩,P j y⟩,rfl⟩
  have sep (i : ι) (k : K i) : ∃ u : U, l i u=1 ∧ C u (gen i k)=0 := by
    cases k with
    | inl y => exact ⟨u₀ i,hu₀ i,innerColumns (u₀ i) (hcore i) y⟩
    | inr p =>
      obtain ⟨⟨j,hji⟩,x⟩ := p
      have hExt : l i ∉ Submodule.span ℂ (Set.range (fun _ : Unit => l j)) := by
        intro H
        rw [show Set.range (fun _ : Unit => l j)={l j} by simp] at H
        obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp H
        exact distinct i j hji.symm ⟨c,hc.symm⟩
      obtain ⟨u,hui,huj⟩ := normalized_external_input (l i) (fun _ : Unit => l j) hExt
      refine ⟨u,hui,?_⟩
      change C u (emb j x)=0
      rw [old,huj (),zero_smul]
  choose Jp oldp using (fun i => normalized_old_pure_group_has_primed_isometry C Cp g U
    (l i) (emb i) (J i) (fun u => old u i) (u₀ i) (hu₀ i))
  exact ⟨Jp,u₀,K,gen,fun u i x=>oldp i u x,hu₀,cover,sep⟩

#print axioms actual_old_external_geometry_supplies_primed_embeddings_and_generators
end PPTRank
