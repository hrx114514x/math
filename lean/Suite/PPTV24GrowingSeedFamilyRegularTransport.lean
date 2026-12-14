import Suite.PPTV24GrowingSeedScalarPairGerm
import Suite.PPTV24GrowingSeedBranchOverlap
import Suite.PPTV24GrowingSeedGermTransport
namespace LeanSuite.PPTSlot
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {B L I : Type} [Fintype B] [DecidableEq B] [Fintype L]
  [TopologicalSpace I] [PreconnectedSpace I]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ

def seedHFamilyGerm (d : B→ℂ) (i : L→B) (q : P) (z : L→E) (F : P→L→E) : Prop :=
  AnalyticAt ℂ F q ∧ F q=z ∧
    ∀ k,∀ᶠ x in 𝓝 q,seedFullParameterChart d (i k) (x.1,F x k)=(x.2,0,0,0)

theorem seed_regular_family_path_germ_transport
    (d : B→ℂ) (i : L→B) (q : I→P) (z : I→L→E)
    (qc : Continuous q) (zc : ∀ k,Continuous (fun t=>z t k))
    (zh : ∀ t k,(z t k).1=(q t).2)
    (reg : ∀ t k,seedHRegularAt d (i k) (q t).1 (z t k))
    (D : (L→E)→ℂ) (Da : ∀ b,AnalyticAt ℂ D b)
    (s t : I) (F G : P→L→E)
    (sG : seedHFamilyGerm d i (q s) (z s) F)
    (tG : seedHFamilyGerm d i (q t) (z t) G) :
    (D∘F =ᶠ[𝓝 (q s)] 0) ↔ (D∘G =ᶠ[𝓝 (q t)] 0) := by
  let rel (k : L) (a : P) (p : E) := seedFullParameterChart d (i k) (a.1,p)=(a.2,0,0,0)
  have ex (v : I) (k : L) : ∃ H : P→E,
      AnalyticAt ℂ H (q v) ∧ H (q v)=z v k ∧
      (∀ᶠ a in 𝓝 (q v),rel k a (H a)) ∧
      (∀ᶠ a in 𝓝 (q v,z v k),rel k a.1 a.2 → H a.1=a.2) := by
    obtain ⟨H,HA,H0,HR,HL⟩ := reg v k
    rw [zh v k,Prod.eta] at HA H0 HR
    refine ⟨H,HA,H0,HR,?_⟩
    let move (x : P × E) : (B→ℂ) × E := (x.1.1,x.2)
    have mc : Continuous move := (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have mt : Tendsto move (𝓝 (q v,z v k)) (𝓝 ((q v).1,z v k)) := mc.continuousAt
    filter_upwards [mt.eventually HL] with a e ra
    have h : a.2.1=a.1.2 := congrArg Prod.fst ra
    have eu : seedFullParameterChart d (i k) (move a)=(a.2.1,0,0,0) := by rw [h]; exact ra
    have en : H (a.1.1,a.2.1)=a.2 := e eu
    rw [h,Prod.eta] at en
    exact en
  choose H ha h0 hr hl using ex
  let T (v : I) (a : P) := fun k=>H v k a
  have TA (v : I) : AnalyticAt ℂ (T v) (q v) := analyticAt_pi_iff.mpr (ha v)
  have ov (v : I) : ∀ᶠ w in 𝓝 v,T w =ᶠ[𝓝 (q w)] T v := by
    have O (k : L) := seed_unique_local_branches_overlap q (fun v=>z v k) qc (zc k) (rel k)
      (fun v=>by
        have H0 : q v∈{a : P | rel k a (H v k a)} := mem_of_mem_nhds (hr v k)
        change rel k (q v) (H v k (q v)) at H0
        rwa [h0 v k] at H0)
      (fun v=>H v k) (fun v=>h0 v k) (fun v=>(ha v k).continuousAt)
      (fun v=>hr v k) (fun v=>hl v k) v
    filter_upwards [eventually_all.mpr O] with w ew
    have e : ∀ᶠ a in 𝓝 (q w),∀ k,H w k a=H v k a := eventually_all.mpr ew
    exact e.mono (fun a ha=>funext ha)
  have base (v : I) (K : P→L→E) (Kp : seedHFamilyGerm d i (q v) (z v) K) :
      K =ᶠ[𝓝 (q v)] T v := by
    have W (k : L) : ∀ᶠ p in 𝓝 (q v),K p k=H v k p := by
      let k0 (p : P) : P × E := (p,K p k)
      have A : AnalyticAt ℂ (fun p=>K p k) (q v) := (analyticAt_pi_iff.mp Kp.1) k
      have KC : ContinuousAt k0 (q v) := continuous_id.continuousAt.prodMk A.continuousAt
      have e : k0 (q v)=(q v,z v k) := Prod.ext rfl (congrFun Kp.2.1 k)
      have kt : Tendsto k0 (𝓝 (q v)) (𝓝 (q v,z v k)) := by rw [←e]; exact KC
      filter_upwards [kt.eventually (hl v k),Kp.2.2 k] with a x ra
      exact (x ra).symm
    exact (eventually_all.mpr W).mono (fun a q=>funext q)
  have p := seed_analytic_zero_germ_transport q (fun v=>D∘T v) qc
    (fun v=>(Da (T v (q v))).comp (TA v)) (fun v=>(ov v).mono (fun w e=>e.mono (fun _ h=>congrArg D h))) s t
  have fs : D∘F =ᶠ[𝓝 (q s)] D∘T s := (base s F sG).mono (fun _ e=>congrArg D e)
  have ft : D∘G =ᶠ[𝓝 (q t)] D∘T t := (base t G tG).mono (fun _ e=>congrArg D e)
  exact ⟨fun a=>ft.trans (p.mp (fs.symm.trans a)),fun a=>fs.trans (p.mpr (ft.symm.trans a))⟩

#print axioms seed_regular_family_path_germ_transport
end
end LeanSuite.PPTSlot
