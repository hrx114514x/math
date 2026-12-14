import Suite.PPTV24GrowingSeedHzeroLabeledPath
namespace LeanSuite.PPTSlot
noncomputable section
variable {B : Type} [Fintype B] [LinearOrder B]

theorem seed_hzero_labeled_lift_linear_kernel_zero (d : B→ℝ) (dp : ∀ k,0<d k)
    (hd : Function.Injective d) (i : B) (p : Sym2 B) (w : ℂ)
    (ok : w∉seedHzeroBadSet d i) (ξ τ : ℂ) (η : B→ℂ) (ei : η (seedSymInf p)=0) :
    let k := seedSymInf p
    let q := seedHzeroMove d i w
    let D : B→ℂ := fun b=>d b
    let x := seedHzeroLabeledLift d i p w
    (∀ b,growingSeed_linearTop D x.2.1 x.2.2.1 x.2.2.2 ξ τ η b=0) →
    growingSeed_linearBottom q x.2.2.1 x.2.2.2 τ η=0 → ξ=0∧τ=0∧η=0 := by
  dsimp only
  let k := seedSymInf p
  let l := seedSymSup p
  let D : B→ℂ := fun b=>d b
  let q := seedHzeroMove d i w
  have dI : Function.Injective D := fun _ _ e=>hd (Complex.ofReal_injective e)
  by_cases kl : k=l
  · intro t b
    have t' : ∀ n, growingSeed_linearTop D (-q k*D k-(D k)^2) (q k)
        (Pi.single k 1) ξ τ η n=0 := by
      simpa only [seedHzeroLabeledLift,←show k=seedSymInf p by rfl,
        ←show l=seedSymSup p by rfl,kl,if_true,Prod.snd,Prod.fst] using t
    have b' : growingSeed_linearBottom q (q k) (Pi.single k 1) τ η=0 := by
      simpa only [seedHzeroLabeledLift,←show k=seedSymInf p by rfl,
        ←show l=seedSymSup p by rfl,kl,if_true,Prod.snd,Prod.fst] using b
    exact seed_hzero_singleton_simple_general_s D q dI k
      (fun n nk=>seed_hzero_moving_rate_simple d dp i w ok k n nk.symm) ξ τ η ei t' b'
  · intro t b
    let v := -(D k + D l)
    let y : B→ℂ := Pi.single k 1+Pi.single l (-(v-q k)/(v-q l))
    have t' : ∀ n,growingSeed_linearTop D (D k*D l) v y ξ τ η n=0 := by
      simpa only [seedHzeroLabeledLift,←show k=seedSymInf p by rfl,
        ←show l=seedSymSup p by rfl,kl,if_false,Prod.snd,Prod.fst] using t
    have b' : growingSeed_linearBottom q v y τ η=0 := by
      simpa only [seedHzeroLabeledLift,←show k=seedSymInf p by rfl,
        ←show l=seedSymSup p by rfl,kl,if_false,Prod.snd,Prod.fst] using b
    obtain ⟨vK,vL⟩ := seed_hzero_moving_pair_simple d dp i w ok k l kl
    exact seed_hzero_pair_simple_general_s D q dI k l kl vK vL ξ τ η ei t' b'

#print axioms seed_hzero_labeled_lift_linear_kernel_zero
end
end LeanSuite.PPTSlot
