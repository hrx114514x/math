import Suite.RankV10ProjectiveLineAvoidsFinite
import Suite.RankV10ProductFreeStrictLocalRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2000000
/-- Choose an affine chart avoiding all old nodes and a single direction at
infinity transverse to every occupied projective line. Thus every occupied
line can be written as one nonvertical graph in this common chart. -/
theorem common_affine_chart_and_transverse_direction
    {A I J : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [Fintype I] [Fintype J] (hA : Module.finrank ℂ A=3)
    (x : I → A) (hx : ∀ i, x i≠0)
    (ℓ : J → A →ₗ[ℂ] ℂ) (hℓ : ∀ j, ℓ j≠0)
    (hOcc : ∀ j, ∃ i, ℓ j (x i)=0) :
    ∃ L : A →ₗ[ℂ] ℂ, ∃ v : A, L≠0 ∧
      Module.finrank ℂ (LinearMap.ker L)=2 ∧ (∀ i, L (x i)≠0) ∧
      L v=0 ∧ v≠0 ∧ (∀ j, ℓ j v≠0) := by
  classical
  obtain ⟨L,hL,hD,hX⟩ := projective_line_avoids_finite_points hA (Finset.univ.image x)
    (fun _ hy => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy; exact hx i)
  have hX' (i : I) : L (x i)≠0 := hX _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
  let K := LinearMap.ker L
  let F (j : J) : K →ₗ[ℂ] ℂ := (ℓ j).comp K.subtype
  have hF (j : J) : LinearMap.ker (F j)≠⊤ := by
    intro hu
    obtain ⟨i,hi⟩ := hOcc j
    apply hℓ j
    ext z
    let y := z-(L z/L (x i)) • x i
    have hy : L y=0 := by simp [y,smul_eq_mul,hX' i]
    let yK : K := ⟨y,hy⟩
    have hyK : yK ∈ LinearMap.ker (F j) := hu.symm ▸ Submodule.mem_top
    have hz : ℓ j y=0 := LinearMap.mem_ker.mp hyK
    simpa [y,hi] using hz
  have hBot : (⊥ : Submodule ℂ K)≠⊤ := by
    intro H
    have d := congrArg (fun P : Submodule ℂ K => Module.finrank ℂ P) H
    change Module.finrank ℂ (⊥ : Submodule ℂ K) = Module.finrank ℂ (⊤ : Submodule ℂ K) at d
    rw [finrank_bot,finrank_top] at d
    change 0 = Module.finrank ℂ (LinearMap.ker L) at d
    omega
  let s : Finset (Submodule ℂ K) := insert ⊥ (Finset.univ.image (fun j => LinearMap.ker (F j)))
  obtain ⟨v,hv⟩ := exists_avoiding_finset_proper_complex_submodules s (by
    intro P hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact hBot
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
      exact hF j)
  have hv' (j : J) : ℓ j (v:A)≠0 := hv _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hv0 : (v:A)≠0 := by
    intro hz
    apply hv ⊥ (Finset.mem_insert_self _ _)
    simpa using (Subtype.ext hz : v=0)
  exact ⟨L,v,hL,hD,hX',v.2,hv0,hv'⟩
#print axioms common_affine_chart_and_transverse_direction
/-- Complete a prescribed nonzero vertical direction to an adapted affine basis. -/
theorem affine_basis_with_prescribed_vertical
    {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (hA : Module.finrank ℂ A=3) (L : A →ₗ[ℂ] ℂ) (hL : L≠0)
    (hD : Module.finrank ℂ (LinearMap.ker L)=2)
    (v : A) (hv : L v=0) (hv0 : v≠0) :
    ∃ e : Basis (Fin 3) ℂ A, L (e 0)=1 ∧ L (e 1)=0 ∧ e 2=v := by
  classical
  obtain ⟨x,hx⟩ : ∃ x, L x≠0 := by
    by_contra! H
    apply hL
    ext x
    exact H x
  let x₀ := (L x)⁻¹ • x
  have hx₀ : L x₀=1 := by simp [x₀,smul_eq_mul,hx]
  let K := LinearMap.ker L
  let vK : K := ⟨v,hv⟩
  have hvK : vK≠0 := fun H => hv0 (congrArg Subtype.val H)
  have hSpan : Submodule.span ℂ ({vK}:Set K)≠⊤ := by
    intro H
    have D := finrank_span_singleton (K:=ℂ) hvK
    rw [H,finrank_top] at D
    change Module.finrank ℂ (LinearMap.ker L)=1 at D
    omega
  obtain ⟨u,hu⟩ : ∃ u : K, u∉Submodule.span ℂ ({vK}:Set K) := by
    by_contra H
    apply hSpan
    apply top_unique
    intro u _
    by_contra hu
    exact H ⟨u,hu⟩
  let a : Fin 3 → A := ![x₀,(u:A),v]
  have hi : LinearIndependent ℂ a := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    rw [Fin.sum_univ_three] at hc
    change c 0 • x₀ + c 1 • (u:A) + c 2 • v=0 at hc
    have h₀ := congrArg L hc
    simp only [map_add,map_smul,map_zero,hx₀,show L (u:A)=0 from u.2,hv] at h₀
    have h₀' : c 0=0 := by simpa [smul_eq_mul] using h₀
    have h₂ : c 1 • u + c 2 • vK=0 := Subtype.ext (by simpa [h₀'] using hc)
    have h₁ : c 1=0 := by
      by_contra H
      apply hu
      have he : c 1 • u = -(c 2 • vK) := eq_neg_of_add_eq_zero_left h₂
      have hm' : c 1 • u ∈ Submodule.span ℂ ({vK}:Set K) := he ▸
        (Submodule.span ℂ ({vK}:Set K)).neg_mem
          ((Submodule.span ℂ ({vK}:Set K)).smul_mem (c 2) (Submodule.subset_span (by simp)))
      exact (Submodule.smul_mem_iff _ H).mp hm'
    have h₂' : c 2=0 := by
      have hh : c 2 • vK=0 := by simpa [h₁] using h₂
      exact (smul_eq_zero.mp hh).resolve_right hvK
    intro j
    fin_cases j
    · exact h₀'
    · exact h₁
    · exact h₂'
  let e := basisOfLinearIndependentOfCardEqFinrank hi (by simp [hA])
  have he : (e : Fin 3 → A)=a := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  exact ⟨e,by rw [show e 0=x₀ from congrFun he 0,hx₀],
    by rw [show e 1=(u:A) from congrFun he 1]; exact u.2,
    congrFun he 2⟩
#print axioms affine_basis_with_prescribed_vertical
theorem common_affine_graph_coordinate_system
    {A I J : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [Fintype I] [Fintype J] (hA : Module.finrank ℂ A=3)
    (x : I → A) (hx : ∀ i, x i≠0)
    (ℓ : J → A →ₗ[ℂ] ℂ) (hℓ : ∀ j, ℓ j≠0)
    (hOcc : ∀ j, ∃ i, ℓ j (x i)=0)
    (hDistinct : Function.Injective (fun j => LinearMap.ker (ℓ j))) :
    ∃ L : A →ₗ[ℂ] ℂ, ∃ e : Basis (Fin 3) ℂ A, ∃ a b : J → ℂ,
      (∀ i, L (x i)≠0) ∧ L=e.coord 0 ∧
      Function.Injective (fun j => (a j,b j)) ∧
      (∀ j z, ℓ j z=0 ↔ e.repr z 2=a j*(L z)+b j*(e.repr z 1)) := by
  classical
  obtain ⟨L,v,hL,hD,hX,hv,hv0,hℓv⟩ := common_affine_chart_and_transverse_direction
    hA x hx ℓ hℓ hOcc
  obtain ⟨e,h0,h1,h2⟩ := affine_basis_with_prescribed_vertical hA L hL hD v hv hv0
  let a (j : J) := -(ℓ j (e 0))/(ℓ j v)
  let b (j : J) := -(ℓ j (e 1))/(ℓ j v)
  have hcoord : L=e.coord 0 := by
    apply e.ext
    intro i
    fin_cases i
    · simp [Basis.coord_apply,Basis.repr_self,h0,Finsupp.single_apply]
    · simp [Basis.coord_apply,Basis.repr_self,h1,Finsupp.single_apply]
    · simp [Basis.coord_apply,Basis.repr_self,show L (e 2)=0 by rw [h2,hv],Finsupp.single_apply]
  have hline (j : J) (z : A) : ℓ j z=0 ↔ e.repr z 2=a j*(L z)+b j*(e.repr z 1) := by
    have H := congrArg (ℓ j) (e.sum_repr z)
    rw [Fin.sum_univ_three,map_add,map_add,map_smul,map_smul,map_smul,h2] at H
    simp only [smul_eq_mul] at H
    have G : L z=e.repr z 0 := by rw [hcoord,Basis.coord_apply]
    rw [G]
    have heq : a j*(e.repr z 0)+b j*(e.repr z 1) =
        -((ℓ j (e 0))*(e.repr z 0)+(ℓ j (e 1))*(e.repr z 1))/(ℓ j v) := by
      dsimp [a,b]
      ring
    rw [heq,eq_div_iff (hℓv j)]
    constructor
    · intro hz
      rw [hz] at H
      linear_combination H
    · intro H'
      linear_combination H' - H
  refine ⟨L,e,a,b,hX,hcoord,?_,hline⟩
  intro j k h
  apply hDistinct
  apply Submodule.ext
  intro z
  simp only [LinearMap.mem_ker]
  have ha : a j=a k := congrArg Prod.fst h
  have hb : b j=b k := congrArg Prod.snd h
  rw [hline,hline,ha,hb]
#print axioms common_affine_graph_coordinate_system
end PPTRank
