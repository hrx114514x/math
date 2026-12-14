import Suite.RankV10CommonEigen
import Suite.RankGram

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1800000

private theorem eigenvector_for_concrete_endomorphism
    {B : Type*} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    (T : B →ₗ[ℂ] B) : ∃ (w : B) (r : ℂ), w ≠ 0 ∧ T w = r • w := by
  obtain ⟨w,hw,h⟩ := exists_joint_eigenvector_commuting (fun _ : Unit => T) (fun _ _ => Commute.refl _)
  obtain ⟨r,hr⟩ := h ()
  exact ⟨w,r,hw,hr⟩

/-- A square pencil into the injective slice's fixed target space cannot
have only one exceptional projective line. This proves the source's
pencil contradiction without determinants or multiplicity: the crossed
Gram orthogonality prevents the sole eigenvalue from having a nonzero
generalized-eigenspace step. -/
theorem shared_target_pencil_cannot_have_single_exception
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (fullA : ∀ a, (∀ b, C a b = 0) → a = 0)
    (x u : A) (independent : ∀ r : ℂ, u ≠ r • x)
    (hx : Function.Injective (C x))
    (onlyOne : ∀ (r s : ℂ) (b c : B), b ≠ 0 → c ≠ 0 →
      C (u-r • x) b = 0 → C (u-s • x) c = 0 → r = s) :
    ¬ LinearMap.range (C u) ≤ LinearMap.range (C x) := by
  intro hle
  let R := LinearMap.range (C x)
  let L : B ≃ₗ[ℂ] R := LinearEquiv.ofInjective (C x) hx
  let T : B →ₗ[ℂ] B := L.symm.toLinearMap.comp
    ((C u).codRestrict R (fun b => hle ⟨b,rfl⟩))
  have hT (b : B) : C x (T b) = C u b := by
    exact congrArg Subtype.val (L.apply_symm_apply
      ⟨C u b, hle (show C u b ∈ LinearMap.range (C u) from ⟨b,rfl⟩)⟩)
  have he (r : ℂ) (b : B) : C (u-r • x) b = C x (T b-r • b) := by
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hT]
  obtain ⟨b,r,hb,hbr⟩ := eigenvector_for_concrete_endomorphism T
  have hbz : C (u-r • x) b = 0 := by rw [he,hbr,sub_self,map_zero]
  let S : B →ₗ[ℂ] B := T - r • LinearMap.id
  have hS (v : B) : C (u-r • x) v = C x (S v) := he r v
  have hdis : Disjoint (LinearMap.ker S) (LinearMap.range S) := by
    apply Submodule.disjoint_def.mpr
    intro v hv hVr
    obtain ⟨w,hw⟩ := hVr
    have hvz : C (u-r • x) v = 0 := by rw [hS,LinearMap.mem_ker.mp hv,map_zero]
    have horth := (orthog_of_product_zero g hvz x w).1
    rw [hS,hw] at horth
    exact hx (by simpa only [map_zero] using (@inner_self_eq_zero ℂ _ _ _ _).mp horth)
  have hR : LinearMap.range S = ⊥ := by
    by_contra hn
    let W := LinearMap.range S
    letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
    let SW : W →ₗ[ℂ] W := S.restrict (fun v _ => show S v ∈ W from ⟨v,rfl⟩)
    obtain ⟨w,s,hw,hws⟩ := eigenvector_for_concrete_endomorphism SW
    have hw0 : (w : B) ≠ 0 := fun h => hw (Subtype.ext h)
    have hSw : S (w:B) = s • (w:B) := congrArg Subtype.val hws
    have hTw : T (w:B) = (r+s) • (w:B) := by
      change T (w:B) - r • (w:B) = s • (w:B) at hSw
      rw [add_smul,add_comm]
      exact (sub_eq_iff_eq_add).mp hSw
    have hwz : C (u-(r+s) • x) w = 0 := by rw [he,hTw,sub_self,map_zero]
    have hrs := onlyOne r (r+s) b w hb hw0 hbz hwz
    have hs0 : s = 0 := by
      have h := congrArg (fun z : ℂ => z-r) hrs
      simpa only [sub_self,add_sub_cancel_left] using h.symm
    have hwk : (w:B) ∈ LinearMap.ker S := LinearMap.mem_ker.mpr (by simp [hSw,hs0])
    exact hw0 (Submodule.disjoint_def.mp hdis w hwk w.2)
  have hAll (v : B) : C (u-r • x) v = 0 := by
    have hv : S v ∈ LinearMap.range S := ⟨v,rfl⟩
    rw [hR,Submodule.mem_bot] at hv
    rw [hS,hv,map_zero]
  exact independent r (sub_eq_zero.mp (fullA _ hAll))

#print axioms shared_target_pencil_cannot_have_single_exception
end PPTRank
