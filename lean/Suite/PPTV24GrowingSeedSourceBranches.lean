import Suite.PPTV24GrowingSeedChartContinuation
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Topology
open Filter
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℝ×ℝ×ℝ×(B→ℝ)

def seedSourceOff (d s : B→ℝ) (i j : B) : ℝ :=
  if i=j then 0 else (s j-s i)/(d i-d j)

theorem seedSourceQ_split (d s : B→ℝ) (h : ℝ) (i : B) (y : B→ℝ) :
    (∑ j,growingSeedQ d s h i j*y j)=((d i)^2)*y i+h*(∑ j,seedSourceOff d s i j*y j) := by
  have eq (j : B) : growingSeedQ d s h i j=(if j=i then (d i)^2 else 0)+h*seedSourceOff d s i j := by
    by_cases h : i=j
    · subst j; simp [growingSeedQ,seedSourceOff]
    · simp [growingSeedQ,seedSourceOff,h,Ne.symm h,mul_div_assoc]
  simp_rw [eq,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
  simp [ite_mul,Finset.sum_ite_eq']

theorem seedSource_realChart_to_kernel (d s : B→ℝ) (i : B) (c h : ℝ) (p : E)
    (e : seedChartRealMap d s (seedSourceOff d s) i c p=(h,0,0,0)) :
    growingSeedGram d (growingSeedQ d s h) h s *ᵥ
      prodVec (growingSeedChart p.2.1 p.2.2.1) (fun j=>p.2.2.2 j)=0 := by
  have pH : p.1=h := congrArg Prod.fst e
  have b : (∑ j,(p.2.2.1-s j)*p.2.2.2 j)=0 := congrArg (fun p : E=>p.2.2.1) e
  apply growing_seed_chart_true_kernel
  · intro k
    have t := congrArg (fun p : E=>p.2.2.2 k) e
    have t' : (p.2.1+p.2.2.1*d k+(d k)^2)*p.2.2.2 k+
        p.1*(∑ j,seedSourceOff d s k j*p.2.2.2 j)=0 := t
    rw [pH] at t'
    have rr : (p.2.1+p.2.2.1*d k)*p.2.2.2 k+
        ∑ j,growingSeedQ d s h k j*p.2.2.2 j=0 := by
      rw [seedSourceQ_split]
      linarith only [t']
    exact_mod_cast rr
  · exact_mod_cast b

theorem seed_source_singleton_branch (d : B→ℝ) (dp : ∀ j,0<d j)
    (hd : Function.Injective d) (i : B) :
    ∃ g : ℝ→E, ContinuousAt g 0 ∧ g 0=(0,-2*(d i)^2,d i,Pi.single i 1) ∧
      ∀ᶠ h in 𝓝 (0:ℝ),
        (g h).2.2.2 i=1 ∧
        growingSeedGram d (growingSeedQ d d h) h d *ᵥ
          prodVec (growingSeedChart (g h).2.1 (g h).2.2.1) (fun j=>(g h).2.2.2 j)=0 := by
  have top (k : B) : (-(2:ℝ)*(d i)^2+d i*d k+(d k)^2)*(Pi.single i (1:ℝ) : B→ℝ) k=0 := by
    by_cases ki : k=i
    · subst k; simp; ring
    · simp [Pi.single_apply,ki]
  have bot : (∑ j,(d i-d j)*(Pi.single i (1:ℝ) : B→ℝ) j)=0 := by
    simp [Pi.single_apply,mul_ite,Finset.sum_ite_eq']
  have inj (ξ τ : ℝ) (η : B→ℝ) (ei : η i=0)
      (bot : (∑ j,(d i-d j)*η j)+τ*(∑ j,(Pi.single i (1:ℝ) : B→ℝ) j)=0)
      (top' : ∀ k, (-(2:ℝ)*(d i)^2+d i*d k+(d k)^2)*η k+(ξ+τ*d k)*(Pi.single i (1:ℝ) : B→ℝ) k=0) :
      ξ=0 ∧ τ=0 ∧ η=0 := by
    have ss (j : B) : ((Pi.single i (1:ℝ) : B→ℝ) j:ℂ)=(Pi.single i (1:ℂ): B→ℂ) j := by
      by_cases h : j=i <;> simp [Pi.single_apply,h]
    have tc (k : B) : growingSeed_linearTop (fun j=>(d j:ℂ)) (-2*(d i:ℂ)^2) (d i)
        (Pi.single i 1) ξ τ (fun j=>(η j:ℂ)) k=0 := by
      unfold growingSeed_linearTop
      rw [←ss]
      change ((-(2:ℂ))*(d i:ℂ)^2+(d i:ℂ)*d k+(d k:ℂ)^2)*(η k:ℂ)+
        ((ξ:ℂ)+(τ:ℂ)*d k)*(((Pi.single i (1:ℝ) : B→ℝ) k:ℝ):ℂ)=0
      exact_mod_cast top' k
    have bc : growingSeed_linearBottom (fun j=>(d j:ℂ)) (d i) (Pi.single i 1) τ
        (fun j=>(η j:ℂ))=0 := by
      unfold growingSeed_linearBottom
      simp_rw [←ss]
      exact_mod_cast bot
    have ec : (η i:ℂ)=0 := by exact_mod_cast ei
    obtain ⟨a,b,c⟩ := growingSeed_singleton_linear_injective d dp hd i ξ τ (fun j=>(η j:ℂ)) ec tc bc
    refine ⟨by exact_mod_cast a,by exact_mod_cast b,?_⟩
    funext j
    have x := congrFun c j
    simpa only [Pi.zero_apply] using (show η j = 0 by exact_mod_cast (show (η j:ℂ)=0 from x))
  obtain ⟨g,gc,g0,ge⟩ := seedChartReal_continuation d d (seedSourceOff d d) i 1
    (-2*(d i)^2) (d i) (Pi.single i 1) (by simp) bot top inj
  refine ⟨g,gc,g0,?_⟩
  filter_upwards [ge] with h hh
  refine ⟨?_,seedSource_realChart_to_kernel d d i 1 h (g h) hh⟩
  have z := congrArg (fun p : E=>p.2.1) hh
  change (g h).2.2.2 i-1=0 at z
  exact sub_eq_zero.mp z

#print axioms seed_source_singleton_branch
end
end LeanSuite.PPTSlot
