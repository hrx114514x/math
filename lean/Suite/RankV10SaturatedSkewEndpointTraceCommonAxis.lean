import Suite.RankV10EndpointRectangleTraceSaturation
import Suite.RankV10FullPositiveImageTraceAttainers
import Suite.RankV10ActualGramCrossNormOneIff
namespace PPTRank
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 3500000
/-- The terminal no-skew trace contradiction in actual Gram subspaces.
A saturated endpoint rectangle and positive trace-attaining vectors in
its actual groups force a pair of old normal spaces to share an axis. -/
theorem saturated_skew_endpoint_trace_forces_common_gram_axis
    {E K Q P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype K] [Fintype Q] [Fintype P] [Nonempty Q]
    (L : K → Submodule ℂ E) (I : Submodule ℂ E)
    (q : K → Q) (p : K → P) (hinj : Function.Injective (fun k => (q k,p k)))
    (G : Q → Submodule ℂ E) (bG : ∀ g, OrthonormalBasis (Fin (Module.finrank ℂ (G g))) ℂ (G g))
    (A : ∀ k, G (q k)) (hA : ∀ k, (A k:E)∈L k) (hUnit : ∀ k, ‖A k‖=1)
    (α : Q → ℝ) (β : P → ℝ) (w : K → ℝ)
    (hα : ∀ q, 0<α q) (hβ : ∀ p, 0<β p)
    (βone : ∀ p, β p≤1) (βsum : 1<∑ p,β p)
    (hTrace : ∀ g, α g=∑ i, ‖I.orthogonalProjection (bG g i:E)‖^2)
    (hWeight : ∀ k, 0≤w k) (hW : ∀ k, w k≤β (p k))
    (hProj : ∀ k, ‖I.orthogonalProjection (A k:E)‖^2≤α (q k))
    (hEq : (∑ k,‖I.orthogonalProjection (A k:E)‖^2*w k)=(∑ q,α q)*(∑ p,β p)) :
    ∃ k l, k≠l ∧ ∃ x∈L k, x∈L l ∧ x≠0 := by
  classical
  obtain ⟨hs,hT⟩ := endpoint_rectangle_trace_saturation q p hinj α β
    (fun k => ‖I.orthogonalProjection (A k:E)‖^2) w hα hβ (fun k => sq_nonneg _) hWeight hProj hW hEq
  have hp : ∃ u v : P, u≠v := by
    by_contra! H
    have hP : (Finset.univ : Finset P).card≤1 :=
      Finset.card_le_one.mpr (fun a _ b _ => H a b)
    have H' : (∑ i,β i)≤∑ _i : P, (1:ℝ) := Finset.sum_le_sum fun i _ => βone i
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at H'
    rw [Finset.card_univ] at hP
    exact (not_le_of_gt βsum) (H'.trans (by exact_mod_cast hP))
  obtain ⟨u,v,huv⟩ := hp
  let g : Q := Classical.choice inferInstance
  obtain ⟨k,hk⟩ := hs (g,u)
  obtain ⟨l,hl⟩ := hs (g,v)
  have hk₁ : q k=g := congrArg Prod.fst hk
  have hk₂ : p k=u := congrArg Prod.snd hk
  have hl₁ : q l=g := congrArg Prod.fst hl
  have hl₂ : p l=v := congrArg Prod.snd hl
  have hkl : k≠l := fun H => huv (hk₂.symm.trans (H ▸ hl₂))
  let a : G g := ⟨A k, hk₁ ▸ (A k).2⟩
  let b : G g := ⟨A l, hl₁ ▸ (A l).2⟩
  let T := I.orthogonalProjection.comp (G g).subtypeL
  have hAx : T a≠0 := by
    intro H
    have hh := (hT k).1
    change ‖T a‖^2=α (q k) at hh
    exact (hα (q k)).ne (by simpa [H] using hh)
  have hParallel := full_positive_image_trace_unit_attainers_are_collinear T (bG g)
    a b (hUnit k) (hUnit l) hAx
    (by
      change ‖I.orthogonalProjection (A k:E)‖^2 = ∑ i, ‖I.orthogonalProjection (bG g i:E)‖^2
      rw [←hTrace g,←hk₁]
      exact (hT k).1)
    (by
      change ‖I.orthogonalProjection (A l:E)‖^2 = ∑ i, ‖I.orthogonalProjection (bG g i:E)‖^2
      rw [←hTrace g,←hl₁]
      exact (hT l).1)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hParallel
  have he : r • (A k:E)=(A l:E) := congrArg Subtype.val hr
  have h0 : (A l:E)≠0 := by
    intro H
    have hh := hUnit l
    change ‖(A l:E)‖=1 at hh
    simpa [H] using hh
  exact ⟨k,l,hkl,A l,he ▸ (L k).smul_mem r (hA k),hA l,h0⟩
#print axioms saturated_skew_endpoint_trace_forces_common_gram_axis
end PPTRank
