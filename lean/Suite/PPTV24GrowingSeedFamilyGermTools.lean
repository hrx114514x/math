import Suite.PPTV24GrowingSeedFamilyRegularTransport
namespace LeanSuite.PPTSlot
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {B L : Type} [Fintype B] [DecidableEq B] [Fintype L]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ

theorem seed_choose_family_germ (d : B→ℂ) (i : L→B) (a : P) (y : L→E)
    (yh : ∀ k,(y k).1=a.2) (reg : ∀ k,seedHRegularAt d (i k) a.1 (y k)) :
    ∃ G : P→L→E, seedHFamilyGerm d i a y G := by
  have ex (k : L) := reg k
  choose G ga g0 gr gl using ex
  refine ⟨fun a k=>G k a,?_,funext (fun k=>?_),(fun k=>?_)⟩
  · apply analyticAt_pi_iff.mpr
    intro k
    have h := ga k
    rw [yh,Prod.eta] at h
    exact h
  · have h := g0 k
    rw [yh,Prod.eta] at h
    exact h
  · have h := gr k
    rw [yh,Prod.eta] at h
    exact h

theorem seed_canonical_family_germ_unique (d : B→ℂ) (i : L→B) (a : P) (y : L→E)
    (yh : ∀ k,(y k).1=a.2) (reg : ∀ k,seedHRegularAt d (i k) a.1 (y k))
    (G H : P→L→E) (g : seedHFamilyGerm d i a y G) (h : seedHFamilyGerm d i a y H) :
    G =ᶠ[𝓝 a] H := by
  have ex (k : L) := reg k
  choose V va v0 vr vl using ex
  have overlap (F : P→L→E) (Fh : seedHFamilyGerm d i a y F) :
      F =ᶠ[𝓝 a] (fun x k=>V k x) := by
    have overl (k : L) : ∀ᶠ x in 𝓝 a,F x k=V k x := by
      let m (x : P) : (B→ℂ)×E := (x.1,F x k)
      have FA : AnalyticAt ℂ (fun x=>F x k) a := (analyticAt_pi_iff.mp Fh.1) k
      have mc : ContinuousAt m a := continuous_fst.continuousAt.prodMk FA.continuousAt
      have m0 : m a=(a.1,y k) := Prod.ext rfl (congrFun Fh.2.1 k)
      have mt : Tendsto m (𝓝 a) (𝓝 (a.1,y k)) := by rw [←m0]; exact mc
      filter_upwards [mt.eventually (vl k),Fh.2.2 k] with x xe ef
      have h : (F x k).1=x.2 := congrArg Prod.fst ef
      have hh : seedFullParameterChart d (i k) (m x)=((m x).2.1,0,0,0) := by
        change seedFullParameterChart d (i k) (m x)=((F x k).1,0,0,0)
        rw [h]
        exact ef
      have out : V k (x.1,(F x k).1)=F x k := xe hh
      rw [h,Prod.eta] at out
      exact out.symm
    exact (eventually_all.mpr overl).mono (fun _ h=>funext h)
  exact (overlap G g).trans (overlap H h).symm

theorem seed_family_germ_relabel (d : B→ℂ) (i : L→B) (a : P) (y : L→E)
    (σ : Equiv.Perm L) (ip : ∀ k,i (σ k)=i k)
    (G : P→L→E) (GG : seedHFamilyGerm d i a y G) :
    seedHFamilyGerm d i a (y∘σ) (fun x k=>G x (σ k)) := by
  refine ⟨analyticAt_pi_iff.mpr (fun k=>(analyticAt_pi_iff.mp GG.1) (σ k)),?_,?_⟩
  · funext k
    exact congrFun GG.2.1 (σ k)
  · intro k
    rw [←ip k]
    exact GG.2.2 (σ k)

#print axioms seed_choose_family_germ
#print axioms seed_canonical_family_germ_unique
#print axioms seed_family_germ_relabel
end
end LeanSuite.PPTSlot
