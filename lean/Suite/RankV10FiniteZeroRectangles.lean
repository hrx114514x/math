import Suite.RankV10ZeroFiberIsolation

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 2000000

variable {A B E E' : Type*}
variable [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

private theorem normalize_vec_cplx {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : V) (hv : v ≠ 0) : ∃ t : ℂ, t ≠ 0 ∧ t • v ∈ Metric.sphere (0:V) 1 := by
  let t : ℂ := (↑‖v‖ : ℂ)⁻¹
  refine ⟨t,inv_ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr hv)),?_⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,show ‖t‖ = ‖v‖⁻¹ by
    simp only [t,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg v)],
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- The actual nontrivial product-zero locus in the source's three-dimensional
first space is a finite union of first-line × second-kernel rectangles.
No input finite component list, charts, or Zariski density is assumed.
The finite set comes from the compact normalized zero-pair space and its
locally constant exceptional first line. -/
theorem three_dimensional_gram_product_zeros_finite_rectangles
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A = 3)
    (hr : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ t : Finset A, (∀ x ∈ t, ‖x‖ = 1 ∧ ∃ y : B, y ≠ 0 ∧ C x y = 0) ∧
      ∀ a b, a ≠ 0 → b ≠ 0 →
      (C a b = 0 ↔ ∃ x ∈ t, a ∈ Submodule.span ℂ {x} ∧ b ∈ LinearMap.ker (C x)) := by
  classical
  letI : ProperSpace A := FiniteDimensional.proper_rclike ℂ A
  letI : ProperSpace B := FiniteDimensional.proper_rclike ℂ B
  let Z : Set (A × B) := (Metric.sphere (0:A) 1 ×ˢ Metric.sphere (0:B) 1) ∩
    (fun p : A × B => C p.1 p.2) ⁻¹' {0}
  have hconv := continuous_uncurry_gram_map C
  have hZ : IsCompact Z :=
    ((isCompact_sphere (0:A) 1).prod (isCompact_sphere (0:B) 1)).inter_right
      (isClosed_singleton.preimage hconv)
  let S := Prod.snd '' Z
  have hS : IsCompact S := hZ.image continuous_snd
  have ha (p : Z) : ‖p.1.1‖ = 1 :=
    by simpa only [Metric.mem_sphere,dist_zero_right] using p.2.1.1
  have hb (p : Z) : ‖p.1.2‖ = 1 :=
    by simpa only [Metric.mem_sphere,dist_zero_right] using p.2.1.2
  have ha0 (p : Z) : p.1.1 ≠ 0 := by
    intro hz
    have hh := ha p
    rw [hz,norm_zero] at hh
    norm_num at hh
  have hb0 (p : Z) : p.1.2 ≠ 0 := by
    intro hz
    have hh := hb p
    rw [hz,norm_zero] at hh
    norm_num at hh
  have hloc (p : Z) : ∃ O : Set B, IsOpen O ∧ p.1.2 ∈ O ∧
      ∀ b ∈ O, ∀ a, C a b = 0 → a ∈ Submodule.span ℂ {p.1.1} :=
    zero_fiber_has_locally_constant_first_line C Cp g hA hr p.1.1 p.1.2
      (ha0 p) (hb0 p) p.2.2
  choose O hopen hmem hprop using hloc
  have hcover : S ⊆ ⋃ p : Z, O p := by
    rintro _ ⟨p,hp,rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hmem ⟨p,hp⟩⟩
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover O hopen hcover
  refine ⟨t.image (fun p : Z => p.1.1),?_,?_⟩
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨ha p,p.1.2,hb0 p,p.2.2⟩
  intro a b ha' hb'
  constructor
  · intro hz
    obtain ⟨r,hr0,hrA⟩ := normalize_vec_cplx a ha'
    obtain ⟨s,hs0,hsB⟩ := normalize_vec_cplx b hb'
    have hz' : C a (s • b) = 0 := by simp [map_smul,hz]
    have hzero : (r • a,s • b) ∈ Z := by
      refine ⟨⟨hrA,hsB⟩,?_⟩
      change C (r • a) (s • b) = 0
      simp [map_smul,hz]
    have hB : s • b ∈ S := ⟨(r • a,s • b),hzero,rfl⟩
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (ht hB)
    obtain ⟨hpt,hbO⟩ := Set.mem_iUnion.mp hp
    have haL := hprop p (s • b) hbO a hz'
    refine ⟨p.1.1,Finset.mem_image.mpr ⟨p,hpt,rfl⟩,haL,?_⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp haL
    have hc0 : c ≠ 0 := by
      intro h
      exact ha' (by simpa [h] using hc.symm)
    have hcb : c • C p.1.1 b = 0 := by
      rw [← LinearMap.smul_apply,← map_smul,hc,hz]
    exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hcb).resolve_left hc0)
  · rintro ⟨x,_,haL,hbK⟩
    obtain ⟨r,hrA⟩ := Submodule.mem_span_singleton.mp haL
    rw [← hrA,map_smul,LinearMap.smul_apply,LinearMap.mem_ker.mp hbK,smul_zero]

#print axioms three_dimensional_gram_product_zeros_finite_rectangles
end PPTRank
