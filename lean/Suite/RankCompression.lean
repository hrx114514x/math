import Suite.RankGram
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace PPTRank
section
variable {A B E E' : Type*}
variable [AddCommGroup A] [Module ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
def gramSpan (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U : Submodule ℂ A) (V : Submodule ℂ B) :
    Submodule ℂ E :=
  Submodule.span ℂ {z | ∃ a ∈ U, ∃ b ∈ V, C a b = z}
def zeroFiber (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U : Submodule ℂ A) : Submodule ℂ B :=
  ⨅ a : U, LinearMap.ker (C a)
theorem mem_zeroFiber {C : A →ₗ[ℂ] B →ₗ[ℂ] E} {U : Submodule ℂ A} {b : B} :
    b ∈ zeroFiber C U ↔ ∀ a ∈ U, C a b = 0 := by
  simp only [zeroFiber, Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a a.property⟩
theorem gramSpan_mono (C : A →ₗ[ℂ] B →ₗ[ℂ] E) {U U' : Submodule ℂ A}
    {V V' : Submodule ℂ B} (hU : U ≤ U') (hV : V ≤ V') :
    gramSpan C U V ≤ gramSpan C U' V' := by
  apply Submodule.span_mono
  rintro z ⟨a,ha,b,hb,rfl⟩
  exact ⟨a,hU ha,b,hV hb,rfl⟩
theorem zeroFiber_antitone (C : A →ₗ[ℂ] B →ₗ[ℂ] E) {U U' : Submodule ℂ A}
    (hU : U ≤ U') : zeroFiber C U' ≤ zeroFiber C U := by
  intro b hb
  exact mem_zeroFiber.mpr fun a ha => mem_zeroFiber.mp hb a (hU ha)
theorem gramSpan_disjoint_of_vanishing
    {C : A →ₗ[ℂ] B →ₗ[ℂ] E} {Cp : A → B → E'} (h : CrossGram (fun a b => C a b) Cp)
    (U U' : Submodule ℂ A) (V : Submodule ℂ B) (hV : V ≤ zeroFiber C U') :
    Disjoint (gramSpan C U' ⊤) (gramSpan C U V) := by
  rw [Submodule.disjoint_def]
  have pair_zero (s t : E) (hs : s ∈ gramSpan C U' ⊤) (ht : t ∈ gramSpan C U V) :
      inner (𝕜 := ℂ) s t = 0 := by
    unfold gramSpan at hs ht
    induction hs, ht using Submodule.span_induction₂ with
    | mem_mem s t hs ht =>
        obtain ⟨a,ha,b,_,rfl⟩ := hs
        obtain ⟨a',_,b',hb',rfl⟩ := ht
        exact (orthog_of_product_zero h (mem_zeroFiber.mp (hV hb') a ha) a' b).1
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ ih1 ih2 => simp [inner_add_left, ih1, ih2]
    | add_right _ _ _ _ _ _ ih1 ih2 => simp [inner_add_right, ih1, ih2]
    | smul_left _ _ _ _ _ ih => simp [inner_smul_left, ih]
    | smul_right _ _ _ _ _ ih => simp [inner_smul_right, ih]
  intro x h₁ h₂
  exact (@inner_self_eq_zero ℂ _ _ _ _).mp (pair_zero x x h₁ h₂)
noncomputable def localRankB (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U : Submodule ℂ A) : ℕ :=
  Module.finrank ℂ B - Module.finrank ℂ (zeroFiber C U)
noncomputable def surplus (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U : Submodule ℂ A) : ℕ :=
  Module.finrank ℂ (gramSpan C U ⊤) - localRankB C U
/-- Interface for the imported PPT local-rank inequality on compressions. -/
def CompressedLocalRankBound (C : A →ₗ[ℂ] B →ₗ[ℂ] E) : Prop :=
  ∀ (U : Submodule ℂ A) (Z : Submodule ℂ B), Disjoint Z (zeroFiber C U) →
    Module.finrank ℂ Z ≤ Module.finrank ℂ (gramSpan C U Z)
/-- rank-bound.tex, Lemma 1, conditional only on its stated Gram identity
and cited PPT local-rank inequality. -/
theorem surplus_mono
    {C : A →ₗ[ℂ] B →ₗ[ℂ] E} {Cp : A → B → E'} (h : CrossGram (fun a b => C a b) Cp)
    (hRank : CompressedLocalRankBound C)
    {U U' : Submodule ℂ A} (hU : U' ≤ U) : surplus C U' ≤ surplus C U := by
  let V := zeroFiber C U
  let V' := zeroFiber C U'
  have hVV' : V ≤ V' := zeroFiber_antitone C hU
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl V
  let Z := W ⊓ V'
  have hZV' : Z ≤ V' := inf_le_right
  have hVZ : Disjoint V Z := hW.disjoint.mono_right inf_le_left
  have hZeq : V ⊔ Z = V' := by
    change V ⊔ (W ⊓ V') = V'
    rw [← sup_inf_assoc_of_le W hVV', hW.codisjoint.eq_top, top_inf_eq]
  have hzdim : Module.finrank ℂ V' = Module.finrank ℂ V + Module.finrank ℂ Z := by
    have hd := Submodule.finrank_sup_add_finrank_inf_eq V Z
    rw [hZeq, hVZ.eq_bot, finrank_bot, add_zero] at hd
    exact hd
  let S := gramSpan C U' ⊤
  let T := gramSpan C U Z
  have hst : Disjoint S T := gramSpan_disjoint_of_vanishing h U U' Z hZV'
  have hp : S ⊔ T ≤ gramSpan C U ⊤ :=
    sup_le (gramSpan_mono C hU le_rfl) (gramSpan_mono C le_rfl le_top)
  have hdim : Module.finrank ℂ S + Module.finrank ℂ T ≤ Module.finrank ℂ (gramSpan C U ⊤) := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [hst.eq_bot, finrank_bot, add_zero] at he
    rw [← he]
    exact Submodule.finrank_mono hp
  have hr := hRank U Z hVZ.symm
  change Module.finrank ℂ Z ≤ Module.finrank ℂ T at hr
  have hv := Submodule.finrank_le V'
  change Module.finrank ℂ S - (Module.finrank ℂ B - Module.finrank ℂ V') ≤
    Module.finrank ℂ (gramSpan C U ⊤) - (Module.finrank ℂ B - Module.finrank ℂ V)
  omega

/-- The lower half of the compression rank budget requires only the
full-support version of the local PPT rank theorem. -/
theorem local_rank_le_gram_rank
    {C : A →ₗ[ℂ] B →ₗ[ℂ] E} (hRank : CompressedLocalRankBound C)
    (U : Submodule ℂ A) : localRankB C U ≤ Module.finrank ℂ (gramSpan C U ⊤) := by
  obtain ⟨Z,hZ⟩ := Submodule.exists_isCompl (zeroFiber C U)
  have hd := Submodule.finrank_add_eq_of_isCompl hZ
  have hm := Submodule.finrank_mono
    (gramSpan_mono C (U := U) (U' := U) (V := Z) (V' := ⊤) le_rfl le_top)
  have hh := hRank U Z hZ.disjoint.symm
  unfold localRankB
  omega

/-- Maximality of the first kernel rules out product zeros on its
complement crossed with the common second kernel. -/
theorem maximal_fiber_no_product_zero [FiniteDimensional ℂ A]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (U H : Submodule ℂ A) (hUH : Disjoint U H)
    (hmax : ∀ b : B, b ≠ 0 → Module.finrank ℂ (LinearMap.ker (C.flip b)) ≤ Module.finrank ℂ U)
    {a : A} (ha : a ∈ H) (ha0 : a ≠ 0)
    {b : B} (hb : b ∈ zeroFiber C U) (hb0 : b ≠ 0) :
    C a b ≠ 0 := by
  intro hz
  have hle : U ≤ LinearMap.ker (C.flip b) :=
    fun x hx => LinearMap.mem_ker.mpr (mem_zeroFiber.mp hb x hx)
  have hn : U ≠ LinearMap.ker (C.flip b) := by
    intro eq
    have ak : a ∈ LinearMap.ker (C.flip b) := LinearMap.mem_ker.mpr hz
    exact ha0 (Submodule.disjoint_def.mp hUH a (eq.symm ▸ ak) ha)
  exact (not_lt_of_ge (hmax b hb0)) (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hn))

/-- Each maximal rectangle spends at least p+v-1 ambient dimensions,
with that lower bound supplied by the cited product-free-kernel theorem.
This proves the bound s+p ≤ d+1 used by rank-bound.tex, §2 and five-final.tex. -/
theorem rectangle_rank_budget
    {C : A →ₗ[ℂ] B →ₗ[ℂ] E} {Cp : A → B → E'}
    (h : CrossGram (fun a b => C a b) Cp)
    (hRank : CompressedLocalRankBound C) (U H : Submodule ℂ A)
    [FiniteDimensional ℂ H] (d : ℕ)
    (hd : Module.finrank ℂ E = Module.finrank ℂ B + d)
    (hRectangle : Module.finrank ℂ H + Module.finrank ℂ (zeroFiber C U) - 1 ≤
      Module.finrank ℂ (gramSpan C H (zeroFiber C U))) :
    surplus C U + Module.finrank ℂ H ≤ d + 1 := by
  have hOrth := gramSpan_disjoint_of_vanishing h H U (zeroFiber C U) le_rfl
  have hsum := Submodule.finrank_add_finrank_le_of_disjoint hOrth
  have hq := local_rank_le_gram_rank hRank U
  have hv := Submodule.finrank_le (zeroFiber C U)
  unfold surplus localRankB at *
  omega
end
#print axioms surplus_mono
#print axioms maximal_fiber_no_product_zero
#print axioms rectangle_rank_budget
end PPTRank
