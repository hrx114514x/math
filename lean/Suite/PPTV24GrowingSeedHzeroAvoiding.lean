import Mathlib.Topology.Connected.PathConnected
import Suite.PPTV24GrowingSeedComplexHzero
import Suite.PPTV24GrowingSeedHzeroSimplicity
import Suite.PPTV24GrowingSeedLabels
namespace LeanSuite.PPTSlot
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {B : Type} [Fintype B] [DecidableEq B]

def seedHzeroBadSet (d : B→ℝ) (i : B) : Set ℂ :=
  (fun k : B => -((d i:ℂ)+d k)) '' {k | k≠i}
def seedHzeroMove (d : B→ℝ) (i : B) (w : ℂ) : B→ℂ :=
  Function.update (fun k=>(d k:ℂ)) i w

theorem seed_hzero_moving_endpoint_path (d : B→ℝ) (dp : ∀ k,0<d k)
    (i : B) (w : ℝ) (ok : (w:ℂ)∉seedHzeroBadSet d i) :
    JoinedIn (seedHzeroBadSet d i)ᶜ (d i:ℂ) (w:ℂ) := by
  have start : (d i:ℂ)∉seedHzeroBadSet d i := by
    rintro ⟨k,hk,e⟩
    change -((d i:ℂ)+d k)=(d i:ℂ) at e
    have D : -(d i+d k)=d i := by exact_mod_cast e
    linarith [dp i,dp k]
  let g (x : ℝ) : ℂ := (((1-x)*d i+x*w:ℝ):ℂ)+(((x*(1-x):ℝ):ℂ)*Complex.I)
  have gC : Continuous g := by
    unfold g
    exact (Complex.ofRealCLM.continuous.comp (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))).add
      ((Complex.ofRealCLM.continuous.comp (continuous_id.mul (continuous_const.sub continuous_id))).mul continuous_const)
  have gs : g 0=(d i:ℂ) := by simp [g]
  have gt : g 1=(w:ℂ) := by simp [g]
  refine JoinedIn.ofLine gC.continuousOn gs gt ?_
  rintro z ⟨x,hx,rfl⟩
  by_cases x0 : x=0
  · simpa only [x0,gs] using start
  by_cases x1 : x=1
  · simpa only [x1,gt] using ok
  intro bad
  obtain ⟨k,hk,he⟩ := bad
  have h0 : 0<x := lt_of_le_of_ne hx.1 (Ne.symm x0)
  have h1 : x<1 := lt_of_le_of_ne hx.2 x1
  have eq0 := congrArg Complex.im he
  simp [g,Complex.mul_im] at eq0
  exact eq0.elim h0.ne' (sub_pos.mpr h1).ne'

theorem seed_hzero_moving_rate_simple (d : B→ℝ) (dp : ∀ k,0<d k)
    (i : B) (w : ℂ) (ok : w∉seedHzeroBadSet d i) (k l : B) (kl : k≠l) :
    seedHzeroMove d i w k≠-((d k:ℂ)+d l) := by
  intro e
  by_cases ki : k=i
  · subst k
    exact ok ⟨l,Ne.symm kl,by simpa [seedHzeroMove] using e.symm⟩
  · rw [seedHzeroMove,Function.update_of_ne ki] at e
    have D : d k=-(d k+d l) := by exact_mod_cast e
    linarith [dp k,dp l]

theorem seed_hzero_moving_pair_simple (d : B→ℝ) (dp : ∀ k,0<d k)
    (i : B) (w : ℂ) (ok : w∉seedHzeroBadSet d i) (k l : B) (kl : k≠l) :
    -((d k:ℂ)+d l)≠seedHzeroMove d i w k ∧
    -((d k:ℂ)+d l)≠seedHzeroMove d i w l := by
  refine ⟨(seed_hzero_moving_rate_simple d dp i w ok k l kl).symm,?_⟩
  rw [add_comm]
  exact (seed_hzero_moving_rate_simple d dp i w ok l k kl.symm).symm

theorem seed_hzero_near_collision_avoiding (d : B→ℝ) (i j : B) :
    ∀ᶠ a : ℝ in 𝓝 0, 0<a → -((d i:ℂ)+d j)+(a:ℂ)∉seedHzeroBadSet d i := by
  let t : ℂ := -((d i:ℂ)+d j)
  have Bf : (seedHzeroBadSet d i).Finite := (Set.toFinite {k : B | k≠i}).image _
  have closed : IsClosed ((seedHzeroBadSet d i) \ {t}) := (Bf.subset (diff_subset)).isClosed
  have openC : IsOpen (((seedHzeroBadSet d i) \ {t})ᶜ) := closed.isOpen_compl
  have hmem : t∈((seedHzeroBadSet d i) \ {t})ᶜ := by simp
  have c : Continuous (fun a : ℝ=>t+(a:ℂ)) := continuous_const.add Complex.ofRealCLM.continuous
  have T : Tendsto (fun a : ℝ=>t+(a:ℂ)) (𝓝 (0:ℝ)) (𝓝 t) := by
    have ca : Tendsto (fun a : ℝ=>t+(a:ℂ)) (𝓝 (0:ℝ)) (𝓝 (t+((0:ℝ):ℂ))) := c.continuousAt
    simpa only [Complex.ofReal_zero,add_zero] using ca
  filter_upwards [T.eventually (openC.mem_nhds hmem)] with a ha ap hw
  exact ha ⟨hw,fun e=>by
    have e' : t+(a:ℂ)=t := e
    have co : (a:ℂ)=0 := add_left_cancel (e'.trans (add_zero t).symm)
    exact ap.ne' (by exact_mod_cast co)⟩

#print axioms seed_hzero_moving_endpoint_path
#print axioms seed_hzero_moving_pair_simple
end
end LeanSuite.PPTSlot
