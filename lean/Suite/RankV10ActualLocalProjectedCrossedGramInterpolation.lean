import Suite.RankV10ActualNormalCurvePencilRecurrence
namespace PPTRank
open scoped InnerProductSpace Classical
set_option maxHeartbeats 4800000
/-- The local source pencil interpolates an actual added row from
the projected crossed Gram pairing, not from assumed scalar samples. -/
theorem actual_local_pencil_correction_from_projected_crossed_gram
    {A B E E' N : Type*} [Fintype N]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (K : Submodule ℂ B) (Kj : N → Submodule ℂ B) (L : Submodule ℂ E)
    (D : B →ₗ[ℂ] E) (Dp : B → E')
    (mix : ∀ v w a, ⟪D v,C a w⟫_ℂ=⟪Cp a v,Dp w⟫_ℂ)
    (hD : ∀ v∈K, D v∈L)
    (hDp : ∀ j w, w∈Kj j → Dp w∈Submodule.span ℂ {z | ∃ a b, b∈Kj j ∧ z=Cp a b})
    (k : ℕ) (hk : 1≤k) (hK : Module.finrank ℂ K=k)
    (U V : K →ₗ[ℂ] L) (hV : Function.Injective V)
    (hTwo : ∀ a : A, ∃ c d : ℂ, ∀ v : K, C a v=(c • U v+d • V v:L))
    (w : Basis (Fin (k+1)) ℂ L)
    (hCurve : ∀ s : ℂ, normalCurve (fun r => w r) (star s) ∈ (LinearMap.range (U+s • V))ᗮ)
    (t : N → ℂ) (many : k+2≤(Finset.univ.image t).card)
    (normal : ∀ j v, (⟪normalCurve (fun r => w r) (star (t j)),v⟫_ℂ=0) ↔
      ∀ a b, b∈Kj j → ⟪(v:E),C a b⟫_ℂ=0) :
    ∃ α β : ℂ, ∀ v : K, D v=(α • U v+β • V v:L) := by
  classical
  let T : K →ₗ[ℂ] L := ((D.comp K.subtype).codRestrict L (fun v => hD v v.2))
  obtain ⟨f,hf,hdeg,hrec,heval⟩ := actual_normal_curve_supplies_pencil_recursion w U V hCurve
  obtain ⟨b,hb,_⟩ := pencil_normal_recursion_constructs_monomial_source_basis k hK f hf U V hV hdeg hrec
  have htest (s : ℂ) (hs : s ∈ Finset.univ.image t) :
      ∃ c : ℂ, ∀ v : K, (f (T v)).eval s=c*(f (V v)).eval s := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
    let fv : K→ₗ[ℂ] ℂ := (Polynomial.leval (t j)).comp (f.comp V)
    let ft : K→ₗ[ℂ] ℂ := (Polynomial.leval (t j)).comp (f.comp T)
    have ker (v : K) (hv : fv v=0) : ft v=0 := by
      change (f (V v)).eval (t j)=0 at hv
      have hU : (f (U v)).eval (t j)=0 := by
        rw [hrec,Polynomial.eval_mul,hv,mul_zero]
      have hOld (a a' : A) (z : B) (hz : z∈Kj j) : ⟪C a v,C a' z⟫_ℂ=0 := by
        obtain ⟨c,d,he⟩ := hTwo a
        rw [he v]
        apply (normal j (c • U v+d • V v)).mp _ a' z hz
        rw [←heval,map_add,map_smul,map_smul,Polynomial.eval_add,
          Polynomial.eval_smul,Polynomial.eval_smul,hU,hv,smul_zero,smul_zero,add_zero]
      change (f (T v)).eval (t j)=0
      rw [heval]
      apply (normal j (T v)).mpr
      intro a z hz
      change ⟪D v,C a z⟫_ℂ=0
      rw [mix]
      refine Submodule.span_induction (p := fun y _ => ⟪Cp a v,y⟫_ℂ=0) ?_ ?_ ?_ ?_ (hDp j z hz)
      · rintro _ ⟨a',b',hb',rfl⟩
        rw [g]
        exact hOld a' a b' hb'
      · simp
      · intro p q _ _ hp hq; simp [inner_add_right,hp,hq]
      · intro r p _ hp; simp [inner_smul_right,hp]
    let b₀ := b ⟨0,by omega⟩
    have hb₀ : fv b₀=1 := by
      change (f (V (b ⟨0,by omega⟩))).eval (t j)=1
      rw [hb]
      simp
    refine ⟨ft b₀,fun v => ?_⟩
    have hzer : fv (v - fv v • b₀)=0 := by
      rw [map_sub,map_smul,hb₀,smul_eq_mul,mul_one,sub_self]
    have H := ker _ hzer
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,mul_comm] at H
    exact H
  obtain ⟨α,β,hαβ⟩ := actual_pencil_local_rigidity_from_neighbor_covectors k hk hK f hf U V T hV hdeg hrec _ many htest
  exact ⟨α,β,fun v => congrArg (fun W : K→ₗ[ℂ] L => (W v:E)) hαβ⟩
#print axioms actual_local_pencil_correction_from_projected_crossed_gram
end PPTRank
