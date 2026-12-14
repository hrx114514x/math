import Suite.PPTActivationComplexChain
import Suite.PPTActivationOrthogonalTensor
import Suite.PPTActivationForwardSeedGame
namespace PPTActivationEncoding
open LeanSuite.PPTSlot
open PPTActivationEffects PPTActivationFiniteGame
open PPTActivationOrthogonal (source_exists_dense_real_orthogonal_family)
open PPTActivationRepresented (actual_seed_scaled_two_PPT_links)
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 4100000
variable {A B X Y L M : Type}
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype L] [Fintype M]
  [DecidableEq A] [DecidableEq B] [DecidableEq L] [DecidableEq M]
  [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty Y] [Nonempty L] [Nonempty M]

/-- Specifically the source projector-game encoding: from any actual PPT
factorization of a perfect resource, construct a genuine nonseparable
composition using precisely two further PPT links. -/
theorem original_perfect_game_adds_two_PPT_links
    (m : ℕ) (R : Matrix (A×B) (A×B) ℂ) (rt : R.trace=1)
    (central : ActivationComplexPPTChain m A B R)
    (U : X→L→Matrix A A ℂ) (V : Y→M→Matrix B B ℂ)
    (u : ∀ x,POVM (U x)) (v : ∀ y,POVM (V y))
    (lose : ∀ f : X→L,∀ g : Y→M,∃ x y,weight R (U x (f x)) (V y (g y))=0) :
    ∃ (A' B' : Type) (_ : Fintype A') (_ : Fintype B') (_ : DecidableEq A') (_ : DecidableEq B'),
      ∃ Z : Matrix (A'×B') (A'×B') ℂ,
      ActivationComplexPPTChain (m+2) A' B' Z ∧ ¬productSeparable Z := by
  classical
  let l := max 2 (max (Fintype.card X) (Fintype.card Y))
  have lx : Fintype.card X≤l := (le_max_left _ _).trans (le_max_right _ _)
  have ly : Fintype.card Y≤l := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K,Q,FK,FQ,DK,DQ,dirs,k0,q0,norms,dense⟩:=source_exists_dense_real_orthogonal_family l
  let T := EncodingCopies dirs l
  let Ω := sumPairPadding (D:=L×A) (E:=M×B) R
  have tΩ : Ω.trace=1 := (padding_trace _).trans rt
  obtain ⟨U',V',u',v',up,vp,uc,vc,eq⟩ := finite_game_naimark_preserves_all_Born R U V u v
  have losing (f : X→L) (g : Y→M) : ∃ x y,weight Ω (U' x (f x)) (V' y (g y))=0 := by
    obtain ⟨x,y,h⟩ := lose f g
    exact ⟨x,y,(eq x y (f x) (g y)).trans h⟩
  have pad : ActivationComplexPPTChain m (DilatedSpace A L) (DilatedSpace B M) Ω := by
    dsimp only [Ω]
    rw [naimark_both_absorb_actual]
    exact activation_chain_post_absorb
      (activation_chain_pre_absorb central _ naimark_pre_psd) _ naimark_post_psd
  have power : ActivationComplexPPTChain m (T→DilatedSpace A L) (T→DilatedSpace B M)
      (partyTensorPower (fun _ : T=>Ω)) := activation_chain_tensor_same_length pad
  obtain ⟨F,G,f,g,w⟩:=source_encoding_with_finite_orthogonality_family dirs norms l lx ly dense
    Ω tΩ U' V' u' v' up vp uc vc losing
  let Z := PPTChoi.choi (G.comp ((mapFromChoi (partyTensorPower (fun _ : T=>Ω))).comp F))
  refine ⟨Q×(T→L),Q×(T→M),inferInstance,inferInstance,inferInstance,inferInstance,Z,?_,?_⟩
  · dsimp only [Z]
    rw [entryContract_from_Choi,entryContract_from_Choi,choi_mapFromChoi]
    exact activation_chain_post_new_link (.cons f power) _ g
  · intro h
    exact w (activation_separable_to_projector_sep Z h)

open PPTActivationForward in
theorem actual_origin_four_link_nonseparable_composition :
    ∃ (A' B' : Type) (_ : Fintype A') (_ : Fintype B') (_ : DecidableEq A') (_ : DecidableEq B'),
      ∃ Z : Matrix (A'×B') (A'×B') ℂ,
      ActivationComplexPPTChain 4 A' B' Z ∧ ¬productSeparable Z := by
  classical
  obtain ⟨game⟩ := actual_six_by_ten_seed_has_perfect_game
  obtain ⟨F,G,f,g,eq⟩ := actual_seed_scaled_two_PPT_links
  have seed : ActivationComplexPPTChain 2 PPTLinks.A PPTLinks.B PPTActivationSeed.normalizedSeed := by
    rw [eq]
    exact .cons f (.one g)
  let R := partyTensorPower (fun _ : Fin game.copies=>PPTActivationSeed.normalizedSeed)
  have tr : R.trace=1 := by
    rw [show R.trace=∏ i : Fin game.copies,PPTActivationSeed.normalizedSeed.trace from
      partyTensorPower_trace _]
    simp [PPTActivationSeed.normalized_seed_kernel_tests.2.1]
  have chain : ActivationComplexPPTChain 2 _ _ R := activation_chain_tensor_same_length seed
  apply original_perfect_game_adds_two_PPT_links 2 R tr chain game.U game.V game.povmA game.povmB
  intro f g
  obtain ⟨x,y,e⟩ := game.classical_fails f g
  exact ⟨x,y,game.perfect x y (f x) (g y) e⟩

#print axioms original_perfect_game_adds_two_PPT_links
#print axioms actual_origin_four_link_nonseparable_composition
end
end PPTActivationEncoding
