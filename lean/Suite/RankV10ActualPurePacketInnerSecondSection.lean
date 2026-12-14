import Suite.RankV10ActualPurePacketInnerSecondShape
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2400000

/-- The concrete inner chart is a section of the old second quotient
inside the common kernel of the actual external blocks. Residual
zero-fiber representatives are constructed, not supplied. -/
theorem actual_pure_packet_inner_chart_reads_old_external_remainder
    {A B E T Γ : Type} [Fintype Γ]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A)
    (P : ActualPureSecondPeeling (C.comp U.subtype)) (f : U→ₗ[ℂ] T)
    (n : Γ→Type) [∀ i,Fintype (n i)]
    (pr : ∀ j,B→ₗ[ℂ] EuclideanSpace ℂ (n j))
    (emb : ∀ j,EuclideanSpace ℂ (n j)→ₗ[ℂ] B) (rem : B→ₗ[ℂ] B)
    (split : ∀ b,b=rem b+∑ j,emb j (pr j b))
    (extSum : ∀ b,rem b=b-∑ i∈(@Finset.univ
      {i : P.index // P.func i∉(LinearMap.ker f).dualAnnihilator} (Fintype.ofFinite _)),
        P.coord i.1 b • P.column i.1)
    (ret : ∀ j (b : P.retained),pr j b=0)
    (inn : ∀ i : P.index,P.func i∈(LinearMap.ker f).dualAnnihilator→∀ j,pr j (P.column i)=0) :
    let Q := LinearMap.range (actualPureInnerSecondEmbedding C U P f)
    ∃ q : B→ₗ[ℂ] Q,
      (∀ b : Q,q b=b) ∧
      (∀ z : Q,∀ j,pr j z=0) ∧
      (∀ b,(∀ j,pr j b=0)→b-(q b:B)∈zeroFiber C U) := by
  classical
  intro Q
  let L := {i : P.index // P.func i∈(LinearMap.ker f).dualAnnihilator}
  let J := actualPureInnerSecondEmbedding C U P f
  let M := P.project.prod (LinearMap.pi (fun i : L=>P.coord i.1))
  let q := J.rangeRestrict.comp M
  obtain ⟨eq,hpr,hco,hJ⟩ := actual_pure_inner_second_embedding_readout C U P f
  refine ⟨q,?_,?_,?_⟩
  · intro b
    obtain ⟨z,hz⟩ := b.property
    have H : M (J z)=z := Prod.ext (hpr z) (funext (hco z))
    apply Subtype.ext
    change J (M (b:B))=(b:B)
    rw [←hz,H]
  · intro b j
    obtain ⟨z,hz⟩ := b.property
    change pr j (b:B)=0
    rw [←hz,eq,map_add,ret,map_sum,zero_add]
    exact Finset.sum_eq_zero (by intro i _; rw [map_smul,inn i.1 i.2 j,smul_zero])
  · intro b hb
    have H : rem b=b := by
      have H := split b
      rw [show (∑ j,emb j (pr j b))=0 by simp [hb],add_zero] at H
      exact H.symm
    have HH := extSum b
    rw [H,eq_comm,sub_eq_self] at HH
    apply mem_zeroFiber.mpr
    intro a ha
    let u : U := ⟨a,ha⟩
    change C u (b-J (M b))=0
    rw [map_sub,eq,map_add,map_sum,sub_eq_zero]
    have hOld := P.actual_expansion u b
    change C u b=C u (P.project b)+
      ∑ i,P.coord i b • C u (P.column i) at hOld
    have hExt : (∑ i : {i : P.index // P.func i∉(LinearMap.ker f).dualAnnihilator},
      P.coord i.1 b • C u (P.column i.1))=0 := by
      have F := congrArg (C u) HH
      simp only [map_sum,map_smul,map_zero] at F
      convert F using 1
      apply actual_finite_sum_is_independent_of_index_instance
    rw [hOld]
    congr 1
    let e := Equiv.sumCompl (fun i : P.index=>P.func i∈(LinearMap.ker f).dualAnnihilator)
    have H := Equiv.sum_comp e (fun i => P.coord i b • C u (P.column i))
    rw [Fintype.sum_sum_type] at H
    rw [←H]
    simp only [e,Equiv.sumCompl_apply_inl,Equiv.sumCompl_apply_inr]
    have z : (∑ i : {i : P.index // ¬P.func i∈(LinearMap.ker f).dualAnnihilator},
      P.coord i.1 b • C u (P.column i.1))=0 := hExt
    rw [z,add_zero]
    simp only [map_smul]
    first | rfl | apply actual_finite_sum_is_independent_of_index_instance

#print axioms actual_pure_packet_inner_chart_reads_old_external_remainder
end PPTRank
