import Suite.RankV10ActualExternalBothOrthogonal
import Suite.RankV10ActualGramCommonShift

namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators ComplexOrder
set_option maxHeartbeats 4000000

/-- A fixed representative change into the actual zero fiber, together
with the genuine old inner/external second decomposition, gives a
single retained projection for both Gram factors. The discarded
support is explicitly orthogonal in both factors. -/
theorem actual_fixed_shift_complement_is_common_second_projection
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (U : Submodule ℂ A) (T Ext : Submodule ℂ B)
    (I : Submodule ℂ E) (Ip : Submodule ℂ E')
    (iS : I≤gramSpan C U ⊤) (ipS : Ip≤primedOldSpan (fun a b=>Cp a b) U)
    (c : IsCompl T (zeroFiber C U⊔Ext))
    (s : T→ₗ[ℂ] zeroFiber C U)
    (factor : ∀ (a : A) (t : T),
      C a ((t:B)-(s t:B))∈I ∧ Cp a ((t:B)-(s t:B))∈Ip)
    (ext : ∀ a b,b∈Ext → C a b∈Iᗮ ∧ Cp a b∈Ipᗮ)
    (hnz : ∃ (a : A) (t : T),C a ((t:B)-(s t:B))≠0)
    (hproper : ∃ b : B,b≠0∧b∈zeroFiber C U⊔Ext) :
    ∃ keepMap : B→ₗ[ℂ] B,
      (∀ a b,C a (keepMap b)∈I ∧ Cp a (keepMap b)∈Ip) ∧
      (∀ a b,C a (b-keepMap b)∈Iᗮ ∧ Cp a (b-keepMap b)∈Ipᗮ) ∧
      (∃ a b,C a (keepMap b)≠0) ∧ (∃ b,b≠0∧keepMap b=0) := by
  let V := zeroFiber C U
  let W := V⊔Ext
  let π := T.linearProjOfIsCompl W c
  let R := T.subtype - V.subtype.comp s
  let keepMap := R.comp π
  have eval (b : B) : keepMap b=(π b:B)-(s (π b):B) := rfl
  have comp_mem (b : B) : b-keepMap b∈W := by
    let w := W.linearProjOfIsCompl T c.symm b
    have hb : (π b:B)+(w:B)=b := Submodule.linear_proj_add_linearProjOfIsCompl_eq_self c b
    have hd : b-keepMap b=(w:B)+(s (π b):B) := by
      rw [eval]
      nth_rw 1 [←hb]
      abel
    rw [hd]
    exact W.add_mem w.property ((show V≤W from le_sup_left) (s (π b)).property)
  have vperp (a : A) (v : V) : C a v∈Iᗮ ∧ Cp a v∈Ipᗮ :=
    ⟨Submodule.orthogonal_le iS
      (unused_second_image_orthogonal C (fun a b=>Cp a b) g U a v.property),
    Submodule.orthogonal_le ipS
      (primed_unused_second_image_orthogonal C (fun a b=>Cp a b) g U a v.property)⟩
  have wperp (a : A) (b : B) (hb : b∈W) : C a b∈Iᗮ ∧ Cp a b∈Ipᗮ := by
    obtain ⟨v,hv,x,hx,rfl⟩ := Submodule.mem_sup.mp hb
    rw [map_add,map_add]
    exact ⟨(Iᗮ).add_mem (vperp a ⟨v,hv⟩).1 (ext a x hx).1,
      (Ipᗮ).add_mem (vperp a ⟨v,hv⟩).2 (ext a x hx).2⟩
  refine ⟨keepMap,fun a b=>by rw [eval];exact factor a (π b),fun a b=>wperp a _ (comp_mem b),?_,?_⟩
  · obtain ⟨a,t,ht⟩ := hnz
    refine ⟨a,(t:B),?_⟩
    have h : π t=t := Submodule.linearProjOfIsCompl_apply_left c t
    rwa [eval,h]
  · obtain ⟨b,hb,hw⟩ := hproper
    refine ⟨b,hb,?_⟩
    have h : π b=0 := Submodule.linearProjOfIsCompl_apply_right c ⟨b,hw⟩
    simp [eval,h]

/-- Actual full-size matrix extremality is ruled out by the fixed
successful inner shift on a complemented second space. -/
theorem actual_fixed_shift_complement_excludes_extreme
    {A B E E' I₀ J₀ : Type*} [Fintype I₀] [Fintype J₀]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (U : Submodule ℂ A) (T Ext : Submodule ℂ B)
    (I : Submodule ℂ E) (Ip : Submodule ℂ E')
    (iS : I≤gramSpan C U ⊤) (ipS : Ip≤primedOldSpan (fun a b=>Cp a b) U)
    (c : IsCompl T (zeroFiber C U⊔Ext)) (s : T→ₗ[ℂ] zeroFiber C U)
    (factor : ∀ (a : A) (t : T),C a ((t:B)-(s t:B))∈I ∧ Cp a ((t:B)-(s t:B))∈Ip)
    (ext : ∀ a b,b∈Ext → C a b∈Iᗮ ∧ Cp a b∈Ipᗮ)
    (hnz : ∃ (a : A) (t : T),C a ((t:B)-(s t:B))≠0)
    (hproper : ∃ b : B,b≠0∧b∈zeroFiber C U⊔Ext)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun i : I₀×J₀=>C (a i.1) (b i.2)))
    (extreme : ∀ Y Z,Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ,0≤r ∧ Y=(r:ℂ)•X) : False := by
  obtain ⟨keepMap,hi,ho,hn,hl⟩ := actual_fixed_shift_complement_is_common_second_projection
    C Cp g U T Ext I Ip iS ipS c s factor ext hnz hproper
  exact actual_fixed_inner_second_projection_excludes_extreme C Cp g fullB I Ip keepMap
    (fun a b=>(hi a b).1) (fun a b=>(hi a b).2) (fun a b=>(ho a b).1) (fun a b=>(ho a b).2)
    hn hl a b X hX extreme

end PPTRank

#print axioms PPTRank.actual_fixed_shift_complement_is_common_second_projection
#print axioms PPTRank.actual_fixed_shift_complement_excludes_extreme

