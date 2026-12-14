import Suite.RankV10FiniteZeroRectangles
import Suite.RankV10TransversePlane

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1800000

/-- Generic injective first direction in the actual finite three-dimensional
zero geometry. A single finite subspace avoidance excludes every projective
secant of exceptional first points; every pencil through the chosen
direction then meets at most one distinct exceptional point. -/
theorem three_dimensional_generic_slice_has_single_pencil_exception
    {A B E E' : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A = 3)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ x : A, x ≠ 0 ∧ Function.Injective (C x) ∧
      ∀ u : A, (∀ r : ℂ, u ≠ r • x) →
        ∀ (r s : ℂ) (b c : B), b ≠ 0 → c ≠ 0 →
          C (u-r • x) b = 0 → C (u-s • x) c = 0 → r = s := by
  classical
  obtain ⟨t,hunit,hrect⟩ := three_dimensional_gram_product_zeros_finite_rectangles C Cp g hA htwo
  let I := {x : A // x ∈ t}
  let W : Option (I × I) → Submodule ℂ A
    | none => ⊥
    | some ij => Submodule.span ℂ {ij.1.1} ⊔ Submodule.span ℂ {ij.2.1}
  have proper (i : Option (I × I)) : W i < ⊤ := by
    apply lt_of_le_of_ne le_top
    intro he
    cases i with
    | none =>
      have h := congrArg (fun V : Submodule ℂ A => Module.finrank ℂ V) he
      simp [W,hA,finrank_bot,finrank_top] at h
    | some ij =>
      let P := Submodule.span ℂ {ij.1.1}
      let Q := Submodule.span ℂ {ij.2.1}
      have hp : ij.1.1 ≠ 0 := by
        intro h
        have hn := (hunit _ ij.1.2).1
        simp [h] at hn
      have hq : ij.2.1 ≠ 0 := by
        intro h
        have hn := (hunit _ ij.2.2).1
        simp [h] at hn
      have hd := Submodule.finrank_sup_add_finrank_inf_eq P Q
      change P ⊔ Q = ⊤ at he
      rw [he,finrank_top,hA,show Module.finrank ℂ P = 1 from finrank_span_singleton hp,
        show Module.finrank ℂ Q = 1 from finrank_span_singleton hq] at hd
      omega
  haveI : Fintype I := inferInstanceAs (Fintype (↑t : Set A))
  obtain ⟨x,hx⟩ := outside_finitely_many_proper_subspaces W proper
  have hx0 : x ≠ 0 := by
    intro h
    exact hx none (by change x ∈ (⊥ : Submodule ℂ A); simp [h])
  have hxinj : Function.Injective (C x) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro b hb
    apply Classical.byContradiction
    intro hn
    have hb0 : b ≠ 0 := fun h => hn (h ▸ Submodule.zero_mem _)
    obtain ⟨v,hvt,hxv,_⟩ := (hrect x b hx0 hb0).mp hb
    apply hx (some (⟨v,hvt⟩,⟨v,hvt⟩))
    change x ∈ Submodule.span ℂ {v} ⊔ Submodule.span ℂ {v}
    simpa only [sup_idem] using hxv
  refine ⟨x,hx0,hxinj,?_⟩
  intro u hu r s b c hb hc hr hs
  apply Classical.byContradiction
  intro hn
  have hr0 : u-r • x ≠ 0 := fun h => hu r (sub_eq_zero.mp h)
  have hs0 : u-s • x ≠ 0 := fun h => hu s (sub_eq_zero.mp h)
  obtain ⟨v,hvt,hrv,_⟩ := (hrect _ b hr0 hb).mp hr
  obtain ⟨w,hwt,hsw,_⟩ := (hrect _ c hs0 hc).mp hs
  let L := W (some (⟨v,hvt⟩,⟨w,hwt⟩))
  have hl : (s-r) • x ∈ L := by
    have he : (s-r) • x = (u-r • x) - (u-s • x) := by rw [sub_smul]; abel
    rw [he]
    have hleft : Submodule.span ℂ {v} ≤ L := le_sup_left
    have hright : Submodule.span ℂ {w} ≤ L := le_sup_right
    exact L.sub_mem (hleft hrv) (hright hsw)
  have hk : s-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  apply hx (some (⟨v,hvt⟩,⟨w,hwt⟩))
  exact (Submodule.smul_mem_iff L hk).mp hl

#print axioms three_dimensional_generic_slice_has_single_pencil_exception
end PPTRank
