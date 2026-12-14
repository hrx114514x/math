import Suite.PPTV24GrowingSeedNoncollidingBranches
import Suite.PPTV24GrowingSeedControlledExchange
import Suite.PPTV24GrowingSeedLabels
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

theorem seedSym_sorted_eq (q : Sym2 B) : Sym2.mk (seedSymInf q,seedSymSup q)=q := by
  apply seedSym_eq
  · change min (seedSymInf q) (seedSymSup q)=_
    exact min_eq_left (seedSymInf_le q)
  · change max (seedSymInf q) (seedSymSup q)=_
    exact max_eq_right (seedSymInf_le q)

theorem seed_actual_other_label_branch (d : B→ℝ) (dp : ∀ k,0<d k) (hd : Function.Injective d)
    (i j : B) (q : Sym2 B) (q1 : q≠Sym2.mk (i,i)) (q2 : q≠Sym2.mk (i,j)) :
    let s := seedCollisionRealRates d i j
    let D (k : B) : ℂ := d k
    ∃ g : ℂ→E, AnalyticAt ℂ g 0 ∧
      ∀ᶠ h in 𝓝 (0:ℂ), seedComplexSimpleChart D s (seedComplexOff D s) (seedSymInf q) 1 (g h)=(h,0,0,0) := by
  dsimp only
  let s := seedCollisionRealRates d i j
  let D (k : B) : ℂ := d k
  have dI : Function.Injective D := by
    intro a b h
    apply hd
    change (d a:ℂ)=(d b:ℂ) at h
    exact_mod_cast h
  let k := seedSymInf q
  let l := seedSymSup q
  have eq : Sym2.mk (k,l)=q := seedSym_sorted_eq q
  by_cases d0 : k=l
  · have kk : k≠i := by
      intro h
      apply q1
      rw [←eq,←d0,h]
    have ex (a : B) (a0 : a≠k) : s k≠-(D k+D a) :=
      seed_collision_other_singletons d dp hd i j k a (Ne.symm a0) (fun e=>kk e.1)
    obtain ⟨g,gc,_,ge⟩ := seed_simple_singleton_complex_branch D s dI k ex
    exact ⟨g,gc,ge⟩
  · have np : ¬((k=i ∧ l=j)∨(k=j ∧ l=i)) := by
      intro h
      apply q2
      rw [←eq]
      rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1,h2]
      · rw [h1,h2]
        exact Sym2.eq_swap
    have e := seed_collision_other_pairs d dp hd i j k l d0 np
    obtain ⟨g,gc,_,ge⟩ := seed_simple_pair_complex_branch D s dI k l d0 e.1 e.2
    exact ⟨g,gc,ge⟩

/-- The actual small collision loop admits single-valued true analytic
lifts of every other seed label; their endpoint does not change. -/
theorem seed_local_collision_exchange_and_other_labels
    (d : B→ℝ) (dp : ∀ k,0<d k) (hd : Function.Injective d) (i j : B) (ij : i≠j) :
    let s := seedCollisionRealRates d i j
    let D (k : B) : ℂ := d k
    let Q := {q : Sym2 B // q≠Sym2.mk (i,i) ∧ q≠Sym2.mk (i,j)}
    ∃ h : ℝ→ℂ, Continuous h ∧ h 0=h 1 ∧ (∀ t,h t≠0) ∧
      ∃ X Y : ℝ→E, Continuous X ∧ Continuous Y ∧ X 1=Y 0 ∧ Y 1=X 0 ∧
        (∀ t : ℝ, X t≠Y t ∧ (X t).1=h t ∧ (Y t).1=h t ∧
          seedCollisionPivotMap D s (seedComplexOff D s) i 1 (X t)=((X t).2.2.1,0,0,0) ∧
          seedCollisionPivotMap D s (seedComplexOff D s) i 1 (Y t)=((Y t).2.2.1,0,0,0)) ∧
        ∃ Z : Q→ℝ→E, (∀ q,Continuous (Z q) ∧ Z q 0=Z q 1) ∧
          ∀ q t, seedComplexSimpleChart D s (seedComplexOff D s) (seedSymInf q.1) 1 (Z q t)=(h t,0,0,0) := by
  dsimp only
  let s := seedCollisionRealRates d i j
  let D (k : B) : ℂ := d k
  let Q := {q : Sym2 B // q≠Sym2.mk (i,i) ∧ q≠Sym2.mk (i,j)}
  have ex (q:Q) := seed_actual_other_label_branch d dp hd i j q.1 q.2.1 q.2.2
  choose G GA GE using ex
  have C (q : Q) : ∃ ε : ℝ,0<ε ∧ ContinuousOn (G q) (Metric.ball 0 ε) := by
    obtain ⟨ε,ep,eball⟩ := Metric.mem_nhds_iff.mp (GA q).eventually_analyticAt
    exact ⟨ε,ep,fun z hz=>(eball hz).continuousAt.continuousWithinAt⟩
  choose ε EP CC using C
  let ok (h : ℂ) :=
    (∀ q : Q,h∈Metric.ball 0 (ε q) ∧
      seedComplexSimpleChart D s (seedComplexOff D s) (seedSymInf q.1) 1 (G q h)=(h,0,0,0))
  have ok0 : ∀ᶠ h in 𝓝 (0:ℂ),ok h := by
    apply Filter.eventually_all.mpr
    intro q
    have e : ∀ᶠ h in 𝓝 (0:ℂ),h∈Metric.ball 0 (ε q) := Metric.ball_mem_nhds _ (EP q)
    exact e.and (GE q)
  have di : Function.Injective D := by
    intro a b h
    change (d a:ℂ)=(d b:ℂ) at h
    exact hd (by exact_mod_cast h)
  have si : s i=-(D i+D j) := by simp [s,D,seedCollisionRealRates]
  have sj : s j≠s i := by
    intro h
    rw [si] at h
    have r : d j=-(d i+d j) := by
      have e : (d j:ℂ)=-((d i:ℂ)+d j) := by simpa [s,D,seedCollisionRealRates,Ne.symm ij] using h
      exact_mod_cast e
    linarith [dp i,dp j]
  obtain ⟨h,hc,h01,H,X,Y,XC,YC,e₁,e₂,eXY⟩ :=
    seed_source_collision_actual_exchange_controlled D s di i j ij si sj ok ok0
  refine ⟨h,hc,h01,fun t=>(H t).1,X,Y,XC,YC,e₁,e₂,eXY,(fun q=>G q∘h),?_,?_⟩
  · intro q
    constructor
    · exact continuous_iff_continuousOn_univ.mpr ((CC q).comp hc.continuousOn (fun t _=>((H t).2 q).1))
    · exact congrArg (G q) h01
  · intro q t
    exact ((H t).2 q).2

#print axioms seed_local_collision_exchange_and_other_labels
end
end LeanSuite.PPTSlot
