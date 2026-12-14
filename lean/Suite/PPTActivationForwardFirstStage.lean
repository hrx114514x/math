import Suite.PPTActivationForwardActualGap
import Suite.PPTActivationForwardTreeValue
import Suite.PPTActivationForwardTensorKernel
import Suite.PPTActivationForwardPaddedSteering
namespace PPTActivationForward
open LeanSuite.PPTSlot (partyTensorPower tensorProductVec)
open PPTActivationFiniteGame PPTActivationSteering PPTActivationEffects
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section
variable {A B I : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
 [Fintype I] [DecidableEq I] [Nonempty A] [Nonempty B]
set_option maxHeartbeats 2200000

structure FiniteTensorSteering (I : Type) (R : Matrix (A×B) (A×B) ℂ) [Fintype I] where
  copies : ℕ
  copies_pos : 0<copies
  X : Type
  [fX : Fintype X]
  [nonemptyX : Nonempty X]
  U : X→(Fin copies→I)→Matrix (Fin copies→A) (Fin copies→A) ℂ
  povm : ∀ x,POVM (U x)
  disjoint_support : ∀ f : X→(Fin copies→I),∀ y : (Fin copies→B)→ℂ,
    (∀ x,y∈Set.range (conditional (partyTensorPower (fun _ : Fin copies=>R)) (U x (f x))).mulVec)→y=0

attribute [instance] FiniteTensorSteering.fX FiniteTensorSteering.nonemptyX

theorem unextendible_zeros_give_actual_finite_tensor_steering
    (R : Matrix (A×B) (A×B) ℂ) (rp : R.PosSemidef)
    (a : I→A→ℂ) (b : I→B→ℂ) (an : ∀ i,LeanSuite.PPTSlot.quadSize (a i)=1)
    (zeros : ∀ i,R*ᵥPPTProductKernel.tensor (a i) (b i)=0)
    (un : ProductListUnextendible a b) : Nonempty (FiniteTensorSteering I R) := by
  classical
  obtain ⟨c,c0,c1,cap⟩ := actual_uniform_spanning_matrix_cap a an
  obtain ⟨n,nc⟩ := exists_pow_lt_of_lt_one (show (0:ℝ)<1/6 by norm_num) c1
  have npos : 0<n := by
    by_contra! h
    have hn : n=0 := Nat.le_zero.mp h
    rw [hn,pow_zero] at nc
    norm_num at nc
  let D := Fin n→A
  let Y := Fin n→B
  let O := Fin n→I
  let X := {t : MaskTree I n // t.valid (dotSpanningMask a)}
  let T := partyTensorPower (fun _ : Fin n=>R)
  let p (x : X) (w : O) := x.1.probability w
  let Q₀ (w : O) := wordProjection (fun i=>aliceForbidden (a i)) w
  let Q (x : X) (w : O) : Matrix D D ℂ := if 0<p x w then Q₀ w else 1
  have tree (y : Y→ℂ) (yn : y≠0) :
      ∃ x : X,∀ w,0<p x w→star (tensorProductVec (fun r=>b (w r))) ⬝ᵥ y≠0 := by
    obtain ⟨t,tgood,test⟩:=active_mask_tree b (dotSpanningMask a)
      (fun _ y ny=>bob_active_is_dot_spanning a b un y ny) n y yn
    exact ⟨⟨t,tgood⟩,test⟩
  let y₀ : Y→ℂ := fun _=>1
  have yne : y₀≠0 := by
    intro h
    have e := congrFun h (fun _=>Classical.choice inferInstance)
    simp [y₀] at e
  letI : Nonempty X := ⟨(tree y₀ yne).choose⟩
  have q0 (w : O) : OrthogonalProjection (Q₀ w) := tensor_forbidden_word_is_projection a an w
  have hQ (x : X) (w : O) : OrthogonalProjection (Q x w) := by
    unfold Q
    split_ifs
    · exact q0 w
    · exact ⟨Matrix.isHermitian_one,one_mul _⟩
  have p0 (x : X) (w : O) : 0≤p x w := mask_tree_probability_nonneg x.1 w
  have ps (x : X) : ∑ w,p x w=1 :=
    mask_tree_probability_sum (dotSpanningMask a) (fun _ h=>h.1) x.1 x.2
  have pad (x : X) (w : O) (hz : p x w=0) : Q x w=1 := by simp [Q,hz]
  have avg (x : X) : ‖∑ w,(p x w:ℂ)•Q x w‖<1/6 := by
    have eq : (∑ w,(p x w:ℂ)•Q x w) =∑ w,(p x w:ℂ)•Q₀ w := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hp : 0<p x w
      · simp [Q,hp]
      · have hz : p x w=0 := le_antisymm (le_of_not_gt hp) (p0 x w)
        simp [hz]
    rw [eq]
    have pp (w : O) : (Q₀ w).PosSemidef := by
      simpa only [(q0 w).1.eq,(q0 w).2] using Matrix.posSemidef_conjTranspose_mul_self (Q₀ w)
    have pmean : (∑ w,(p x w:ℂ)•Q₀ w).PosSemidef :=
      LeanSuite.PPTSlot.quant_source_psd_finite_sum _ _
        (fun w _=>PPTActivationEffects.nonneg_smul (pp w) (p0 x w))
    have cap' := mask_tree_mean_psd_dominated (dotSpanningMask a) (fun i=>aliceForbidden (a i)) c c0
      (fun i=>alice_forbidden_orthogonal (a i) (an i)) cap x.1 x.2
    exact ((matrix_positive_operator_cap_iff _ pmean (c^n) (pow_nonneg c0 _)).2 cap').trans_lt nc
  have pT : T.PosSemidef := LeanSuite.PPTSlot.partyTensorPower_pos _ (fun _=>rp)
  obtain ⟨U,pU,Usteer⟩ := first_stage_steering_with_padding T pT Q hQ p p0 ps avg pad (by
    intro y yn
    obtain ⟨x,ex⟩ := tree y yn
    refine ⟨x,fun w wp=>⟨tensorProductVec (fun t=>b (w t)),ex w wp,?_⟩⟩
    intro z h
    have eq : Q x w=Q₀ w := if_pos wp
    rw [eq] at h
    exact tensor_forbidden_kernel_transfer R a b zeros w z h)
  exact ⟨⟨n,npos,X,U,pU,Usteer⟩⟩

#print axioms unextendible_zeros_give_actual_finite_tensor_steering
end
end PPTActivationForward
