import Suite.FranklV22YZActualSecondPlane
import Suite.FranklV22YZSecondPlaneEndpointWeight
import Suite.FranklV22YZEndpointSharpActual
import Suite.FranklV22YZClosedRateCell
import Suite.FranklV22YZGateEnergy
import Suite.FranklV22YZExteriorPlaneLift
namespace FranklV22YZActualSecondPlane
open Real Set FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
noncomputable def gateAtom (t : Gate) (x : ℝ) : ℝ := by
  classical
  exact (t.w:ℝ)*((if (t.cut:ℝ)≤x then 2*(t.a:ℝ)*g x+(t.b:ℝ)^2*x else 2*(t.b:ℝ)*g x)-
    (t.a:ℝ)^2-(t.b:ℝ)^2)
noncomputable def markAtom (qL qR : ℚ) (t : Weight) (x : ℝ) : ℝ := by
  classical
  exact (t.w:ℝ)*(0.15135016*(qL:ℝ)^3*
    (3*(t.cut:ℝ)^2*(if x≤0.02 then 1-x else 0)-2*(t.cut:ℝ)^3)-
    0.10922534*(qR:ℝ)*(if x≤0.02 then x else 0))
noncomputable def fChordRate (p : Plane) (x : ℝ) :=
  ((p.box.fl:ℝ)+(p.box.fr:ℝ))*f x - (p.box.fl:ℝ)*(p.box.fr:ℝ)
noncomputable def endAtom (p : Plane) (t : Weight) (x : ℝ) : ℝ :=
  (t.w:ℝ)*(-0.1139108*fChordRate p x+0.02868273*
    (2*(t.cut:ℝ)*FranklV22YZEndpointCompact.endpointFeature x-(t.cut:ℝ)^2))
theorem gate_group (ts : List Gate) (x : ℝ) :
    (ts.map (fun t=>gateAtom t x)).sum =
      -(ts.map (fun t => (t.w:ℝ)*((t.a:ℝ)^2+(t.b:ℝ)^2))).sum+
      ((ts.map (fun t => if (t.cut:ℝ)≤x then (t.w:ℝ)*(t.b:ℝ)^2 else 0)).sum)*x+
      ((ts.map (fun t => 2*(t.w:ℝ)*(if (t.cut:ℝ)≤x then (t.a:ℝ) else (t.b:ℝ)))).sum)*g x := by
  classical
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    unfold gateAtom
    split_ifs <;> ring
theorem mark_group (qL qR : ℚ) (ts : List Weight) (x : ℝ) :
    (ts.map (fun t=>markAtom qL qR t x)).sum =
      -(ts.map (fun t => (t.w:ℝ)*2*0.15135016*(qL:ℝ)^3*(t.cut:ℝ)^3)).sum+
      (if x≤0.02 then (ts.map (fun t => (t.w:ℝ)*3*0.15135016*(qL:ℝ)^3*(t.cut:ℝ)^2)).sum else 0)+
      (if x≤0.02 then -(ts.map (fun t => (t.w:ℝ)*0.10922534*(qR:ℝ))).sum-
        (ts.map (fun t => (t.w:ℝ)*3*0.15135016*(qL:ℝ)^3*(t.cut:ℝ)^2)).sum else 0)*x := by
  classical
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    unfold markAtom
    split_ifs <;> ring
theorem endpoint_group (p : Plane) (ts : List Weight) (x : ℝ) :
    (ts.map (fun t=>endAtom p t x)).sum =
      (ts.map (fun t=>(t.w:ℝ))).sum*(-0.1139108*fChordRate p x)
      +(ts.map (fun t=>(t.w:ℝ)*2*0.02868273*(t.cut:ℝ))).sum*FranklV22YZEndpointCompact.endpointFeature x
      -(ts.map (fun t=>(t.w:ℝ)*0.02868273*(t.cut:ℝ)*(t.cut:ℝ))).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    unfold endAtom
    ring
#print axioms gate_group
#print axioms mark_group
#print axioms endpoint_group
end FranklV22YZActualSecondPlane
namespace FranklV22YZActualSecondPlane
open Real Set FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave FranklV22YZSecondPlaneEndpointWeight
noncomputable def momentAtom (p : Plane) (x : ℝ) : ℝ :=
  (((p.moments[1]!:ℚ):ℝ)-((p.moments[0]!:ℚ):ℝ))*x+
  (((p.moments[3]!:ℚ):ℝ)-((p.moments[2]!:ℚ):ℝ))*h x+
  (((p.moments[5]!:ℚ):ℝ)-((p.moments[4]!:ℚ):ℝ))*f x+
  (((p.moments[7]!:ℚ):ℝ)-((p.moments[6]!:ℚ):ℝ))*qRate x-
    ((List.zipWith (·*·) p.moments
      [-0.61120,0.61230,-0.09,0.295,-p.box.fl,p.box.fr,-p.box.ql,p.box.qr]).sum:ℚ)
private theorem rat_cast_list_sum (s : List ℚ) : ((s.sum:ℚ):ℝ)=(s.map fun x:ℚ=>(x:ℝ)).sum := by
  induction s with
  | nil => simp
  | cons t s ih => simp [ih]
theorem literal_plane_decomposition (p : Plane) (x : ℝ) :
    realPlane p x = -fChordRate p x+0.20308538*(x-0.61120)
      +(p.gates.map (fun t=>gateAtom t x)).sum
      +(p.marks.map (fun t=>markAtom p.box.ql p.box.qr t x)).sum
      +(p.endpoints.map (fun t=>endAtom p t x)).sum+momentAtom p x := by
  classical
  rw [gate_group,mark_group,endpoint_group]
  unfold realPlane actualScore coefficientsAt momentAtom fChordRate qRate
  dsimp only
  push_cast
  simp only [rat_cast_list_sum,List.map_map,Function.comp_def,apply_ite]
  push_cast
  have H : (((FranklV22YZSecondTierBreakpoints.bands.filter (fun w => decide ((w.cut:ℝ)≤x))).foldl
      (fun a w=>max a w.w) 0:ℚ):ℝ)=FranklV22YZEndpointCompact.weight x := actual_weight_matches x
  rw [H]
  unfold FranklV22YZEndpointCompact.endpointFeature z
  simp only [not_lt]
  split_ifs <;> push_cast <;>
    (try simp only [rat_cast_list_sum,List.map_map,Function.comp_def,apply_ite]) <;>
    push_cast <;> ring
#print axioms literal_plane_decomposition
end FranklV22YZActualSecondPlane
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
noncomputable def WAvg {I : Type*} [Fintype I] (w : I→ℝ) (v : I→ℝ) := ∑ i,w i*v i
theorem avg_add {I : Type*} [Fintype I] (w a b : I→ℝ) :
    WAvg w (fun i=>a i+b i)=WAvg w a+WAvg w b := by
  simp [WAvg,mul_add,sum_add_distrib]
theorem avg_sub {I : Type*} [Fintype I] (w a b : I→ℝ) :
    WAvg w (fun i=>a i-b i)=WAvg w a-WAvg w b := by
  simp [WAvg,mul_sub,sum_sub_distrib]
theorem avg_const {I : Type*} [Fintype I] (w : I→ℝ) (c : ℝ) (hw : ∑ i,w i=1) :
    WAvg w (fun _=>c)=c := by simp [WAvg,←sum_mul,hw]
theorem avg_scale {I : Type*} [Fintype I] (w a : I→ℝ) (c : ℝ) :
    WAvg w (fun i=>c*a i)=c*WAvg w a := by
  unfold WAvg
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring
theorem avg_list {I T : Type*} [Fintype I] (w : I→ℝ) (v : T→I→ℝ) (ts : List T) :
    WAvg w (fun i=>(ts.map (fun t=>v t i)).sum)=(ts.map (fun t=>WAvg w (v t))).sum := by
  induction ts with
  | nil => simp [WAvg]
  | cons t ts ih => simp only [List.map_cons,List.sum_cons, avg_add,ih]
noncomputable def gAbove {I : Type*} [Fintype I] (w x : I→ℝ) (t : ℝ) :=
  WAvg w (fun i=>if t≤x i then g (x i) else 0)
noncomputable def gBelow {I : Type*} [Fintype I] (w x : I→ℝ) (t : ℝ) :=
  WAvg w (fun i=>if t≤x i then 0 else g (x i))
noncomputable def aAbove {I : Type*} [Fintype I] (w x : I→ℝ) (t : ℝ) :=
  WAvg w (fun i=>if t≤x i then x i else 0)
theorem gate_atom_avg {I : Type*} [Fintype I] (w x : I→ℝ) (hW : ∑ i,w i=1) (t : Gate) :
    WAvg w (fun i=>gateAtom t (x i)) =
      (t.w:ℝ)*(2*(t.a:ℝ)*gAbove w x (t.cut:ℝ)+2*(t.b:ℝ)*gBelow w x (t.cut:ℝ)+
        (t.b:ℝ)^2*aAbove w x (t.cut:ℝ)-(t.a:ℝ)^2-(t.b:ℝ)^2) := by
  classical
  have E (i : I) : gateAtom t (x i) =
      (t.w:ℝ)*(2*(t.a:ℝ)*(if (t.cut:ℝ)≤x i then g (x i) else 0)
      +2*(t.b:ℝ)*(if (t.cut:ℝ)≤x i then 0 else g (x i))+
      (t.b:ℝ)^2*(if (t.cut:ℝ)≤x i then x i else 0)-(t.a:ℝ)^2-(t.b:ℝ)^2) := by
    unfold gateAtom
    split_ifs <;> ring
  simp_rw [E]
  unfold gAbove gBelow aAbove
  rw [avg_scale,avg_sub,avg_sub,avg_add,avg_add]
  rw [avg_const _ _ hW,avg_const _ _ hW,avg_scale,avg_scale,avg_scale]
noncomputable def markEll {I : Type*} [Fintype I] (w x : I→ℝ) :=
  WAvg w (fun i=>if x i≤0.02 then 1-x i else 0)
noncomputable def markLeak {I : Type*} [Fintype I] (w x : I→ℝ) :=
  WAvg w (fun i=>if x i≤0.02 then x i else 0)
theorem mark_atom_avg {I : Type*} [Fintype I] (w x : I→ℝ) (hW : ∑ i,w i=1) (qL qR : ℚ) (t : Weight) :
    WAvg w (fun i=>markAtom qL qR t (x i)) =
      (t.w:ℝ)*(0.15135016*(qL:ℝ)^3*
        (3*(t.cut:ℝ)^2*markEll w x-2*(t.cut:ℝ)^3)-0.10922534*(qR:ℝ)*markLeak w x) := by
  classical
  unfold markAtom markEll markLeak
  rw [avg_scale,avg_sub,avg_scale,avg_sub]
  rw [avg_const _ _ hW,avg_scale,avg_scale]
noncomputable def jMoment {I : Type*} [Fintype I] (w x : I→ℝ) :=
  WAvg w (fun i=>FranklV22YZEndpointCompact.endpointFeature (x i))
noncomputable def fChord {I : Type*} [Fintype I] (p : Plane) (w x : I→ℝ) :=
  ((p.box.fl:ℝ)+(p.box.fr:ℝ))*WAvg w (fun i=>f (x i))-(p.box.fl:ℝ)*(p.box.fr:ℝ)
theorem end_atom_avg {I : Type*} [Fintype I] (p : Plane) (w x : I→ℝ) (hW : ∑ i,w i=1) (t : Weight) :
    WAvg w (fun i=>endAtom p t (x i)) =
      (t.w:ℝ)*(-0.1139108*fChord p w x+0.02868273*(2*(t.cut:ℝ)*jMoment w x-(t.cut:ℝ)^2)) := by
  unfold endAtom fChordRate fChord jMoment
  rw [avg_scale,avg_add,avg_scale,avg_scale,avg_sub,avg_sub]
  rw [avg_const _ _ hW,avg_const _ _ hW,avg_scale,avg_scale]
#print axioms gate_atom_avg
#print axioms mark_atom_avg
#print axioms end_atom_avg
end FranklV22YZActualSecondPlane
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
theorem eighth_list_decompose {α : Type*} (s : List α) (H : s.length=8) :
    ∃ a b c d e f g h,s=[a,b,c,d,e,f,g,h] := by
  rcases s with _|⟨a,s⟩ <;> simp at H
  rcases s with _|⟨b,s⟩ <;> simp at H
  rcases s with _|⟨c,s⟩ <;> simp at H
  rcases s with _|⟨d,s⟩ <;> simp at H
  rcases s with _|⟨e,s⟩ <;> simp at H
  rcases s with _|⟨f,s⟩ <;> simp at H
  rcases s with _|⟨g,s⟩ <;> simp at H
  rcases s with _|⟨h,s⟩ <;> simp at H
  have S : s=[] := by simpa using H
  exact ⟨a,b,c,d,e,f,g,h,by rw [S]⟩
theorem actual_second_moment_sign_bound {I : Type*} [Fintype I] (p : Plane) (w x : I→ℝ)
    (hw : ∑ i,w i=1) (hLen : p.moments.length=8) (hSigns : ∀ z∈p.moments,0≤z)
    (hm : WAvg w x∈Icc (0.61120:ℝ) 0.61230)
    (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295)
    (hf : WAvg w (fun i=>f (x i))∈Icc (p.box.fl:ℝ) (p.box.fr:ℝ))
    (hq : WAvg w (fun i=>qRate (x i))∈Icc (p.box.ql:ℝ) (p.box.qr:ℝ)) :
    WAvg w (fun i=>momentAtom p (x i))≤0 := by
  classical
  obtain ⟨a,b,c,d,e,f₀,g,h₀,H⟩ := eighth_list_decompose p.moments hLen
  have a0 : 0≤(a:ℝ) := Rat.cast_nonneg.mpr (hSigns a (by simp [H]))
  have b0 : 0≤(b:ℝ) := Rat.cast_nonneg.mpr (hSigns b (by simp [H]))
  have c0 : 0≤(c:ℝ) := Rat.cast_nonneg.mpr (hSigns c (by simp [H]))
  have d0 : 0≤(d:ℝ) := Rat.cast_nonneg.mpr (hSigns d (by simp [H]))
  have e0 : 0≤(e:ℝ) := Rat.cast_nonneg.mpr (hSigns e (by simp [H]))
  have f0 : 0≤(f₀:ℝ) := Rat.cast_nonneg.mpr (hSigns f₀ (by simp [H]))
  have g0 : 0≤(g:ℝ) := Rat.cast_nonneg.mpr (hSigns g (by simp [H]))
  have h0 : 0≤(h₀:ℝ) := Rat.cast_nonneg.mpr (hSigns h₀ (by simp [H]))
  have A := mul_le_mul_of_nonneg_left hm.1 a0
  have B := mul_le_mul_of_nonneg_left hm.2 b0
  have C := mul_le_mul_of_nonneg_left he.1 c0
  have D := mul_le_mul_of_nonneg_left he.2 d0
  have E := mul_le_mul_of_nonneg_left hf.1 e0
  have F := mul_le_mul_of_nonneg_left hf.2 f0
  have G := mul_le_mul_of_nonneg_left hq.1 g0
  have U := mul_le_mul_of_nonneg_left hq.2 h0
  unfold momentAtom
  rw [H,avg_sub,avg_add,avg_add,avg_add]
  rw [avg_const _ _ hw,avg_scale,avg_scale,avg_scale,avg_scale]
  simp only [List.getElem!_cons_zero,List.getElem!_cons_succ,List.zipWith,List.sum_cons,List.sum_nil]
  push_cast
  nlinarith only [A,B,C,D,E,F,G,U]
#print axioms actual_second_moment_sign_bound
end FranklV22YZActualSecondPlane
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
theorem literal_plane_integral {I : Type*} [Fintype I] (p : Plane) (w x : I→ℝ)
    (hw : ∑ i,w i=1) :
    WAvg w (fun i=>realPlane p (x i)) =
      -fChord p w x+0.20308538*(WAvg w x-0.61120)+
       (p.gates.map (fun t => (t.w:ℝ)*(2*(t.a:ℝ)*gAbove w x (t.cut:ℝ)+
         2*(t.b:ℝ)*gBelow w x (t.cut:ℝ)+(t.b:ℝ)^2*aAbove w x (t.cut:ℝ)-(t.a:ℝ)^2-(t.b:ℝ)^2))).sum+
       (p.marks.map (fun t => (t.w:ℝ)*(0.15135016*(p.box.ql:ℝ)^3*
         (3*(t.cut:ℝ)^2*markEll w x-2*(t.cut:ℝ)^3)-0.10922534*(p.box.qr:ℝ)*markLeak w x))).sum+
       (p.endpoints.map (fun t => (t.w:ℝ)*(-0.1139108*fChord p w x+0.02868273*
         (2*(t.cut:ℝ)*jMoment w x-(t.cut:ℝ)^2)))).sum+
       WAvg w (fun i=>momentAtom p (x i)) := by
  simp_rw [literal_plane_decomposition]
  rw [avg_add,avg_add,avg_add,avg_add,avg_add]
  rw [avg_list,avg_list,avg_list]
  simp_rw [gate_atom_avg w x hw,mark_atom_avg w x hw,end_atom_avg p w x hw]
  unfold fChordRate fChord
  simp_rw [neg_sub]
  rw [avg_sub,avg_scale,avg_scale,avg_scale,avg_sub,avg_const _ _ hw,avg_const _ _ hw]
#print axioms literal_plane_integral
end FranklV22YZActualSecondPlane
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave FranklV22YZExteriorPlaneLift
theorem list_map_le {T : Type*} (ts : List T) (f g : T→ℝ) (h : ∀ x∈ts,f x≤g x) :
    (ts.map f).sum≤(ts.map g).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h t (by simp)) (ih (fun x hx=>h x (by simp [hx])))
theorem list_map_nn {T : Type*} (ts : List T) (f : T→ℝ) (h : ∀ x∈ts,0≤f x) :
    0≤(ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_nonneg (h t (by simp)) (ih (fun x hx=>h x (by simp [hx])))
theorem signed_dual_budgets (p : Plane) (h : planeOK p=true) :
    p.moments.length=8 ∧ (∀ z∈p.moments,0≤z) ∧
    (∀ t∈p.gates,0≤(t.w:ℝ)) ∧
    (∀ t∈p.marks,0≤(t.w:ℝ) ∧ 0≤(t.cut:ℝ)) ∧
    (∀ t∈p.endpoints,0≤(t.w:ℝ)) ∧
    (p.endpoints.map (fun t=>(t.w:ℝ))).sum≤1 ∧
    (p.gates.map (fun t=>(t.w:ℝ))).sum≤0.21496164+0.02162026*(p.endpoints.map (fun t=>(t.w:ℝ))).sum ∧
    (p.marks.map (fun t=>(t.w:ℝ))).sum≤1 := by
  classical
  simp only [planeOK,Bool.and_eq_true] at h
  have L : decide (0≤p.box.fl ∧ p.box.fl<p.box.fr ∧ 0≤p.box.ql ∧ p.box.ql<p.box.qr ∧ p.moments.length=8)=true := by tauto
  have M : p.moments.all (fun x=>decide (0≤x))=true := by tauto
  have G : p.gates.all gateOK=true := by tauto
  have W : p.marks.all weightOK=true := by tauto
  have E : p.endpoints.all weightOK=true := by tauto
  have B : decide ((p.endpoints.map Weight.w).sum≤1 ∧
      (p.gates.map Gate.w).sum≤gateBudget+extraGate*(p.endpoints.map Weight.w).sum ∧
      (p.marks.map Weight.w).sum≤1)=true := by tauto
  obtain ⟨e,g,m⟩ := of_decide_eq_true B
  refine ⟨(of_decide_eq_true L).2.2.2.2,fun z hz=>of_decide_eq_true (List.all_eq_true.mp M z hz),?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have F := of_decide_eq_true (List.all_eq_true.mp G t ht)
    exact Rat.cast_nonneg.mpr F.2.2.2.2
  · intro t ht
    have F := of_decide_eq_true (List.all_eq_true.mp W t ht)
    exact ⟨Rat.cast_nonneg.mpr F.2.2,Rat.cast_nonneg.mpr F.1⟩
  · intro t ht
    have F := of_decide_eq_true (List.all_eq_true.mp E t ht)
    exact Rat.cast_nonneg.mpr F.2.2
  · have H : ((p.endpoints.map Weight.w).sum:ℝ)≤(1:ℚ) := Rat.cast_le.mpr e
    push_cast at H
    simpa only [rat_cast_list_sum,List.map_map,Function.comp_def] using H
  · have H : ((p.gates.map Gate.w).sum:ℝ)≤((gateBudget+extraGate*(p.endpoints.map Weight.w).sum:ℚ):ℝ) :=
      Rat.cast_le.mpr g
    unfold gateBudget extraGate at H
    push_cast at H
    simpa only [rat_cast_list_sum,List.map_map,Function.comp_def] using H
  · have H : ((p.marks.map Weight.w).sum:ℝ)≤(1:ℚ) := Rat.cast_le.mpr m
    push_cast at H
    simpa only [rat_cast_list_sum,List.map_map,Function.comp_def] using H
#print axioms signed_dual_budgets
end FranklV22YZActualSecondPlane
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave FranklV22YZExteriorPlaneLift
theorem actual_integrated_dual_bound {I : Type*} [Fintype I] (p : Plane) (w x : I→ℝ) (P : ℝ)
    (hp : planeOK p=true) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : WAvg w x∈Icc (0.61120:ℝ) 0.61230)
    (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295)
    (hf : WAvg w (fun i=>f (x i))∈Icc (p.box.fl:ℝ) (p.box.fr:ℝ))
    (hq : WAvg w (fun i=>qRate (x i))∈Icc (p.box.ql:ℝ) (p.box.qr:ℝ))
    (hP : 0≤P)
    (hGate : ∀ t∈p.gates,(gAbove w x (t.cut:ℝ))^2+
      (gBelow w x (t.cut:ℝ))^2/(1-aAbove w x (t.cut:ℝ))≤P)
    (hA : ∀ t∈p.gates,aAbove w x (t.cut:ℝ)≤1)
    (hZ : ∀ t∈p.gates,aAbove w x (t.cut:ℝ)=1→gBelow w x (t.cut:ℝ)=0) :
    WAvg w (fun i=>realPlane p (x i))≤
      0.21496164*P-fChord p w x+0.20308538*(WAvg w x-0.61120)+
      max 0 (0.02162026*P-0.1139108*fChord p w x+0.02868273*(jMoment w x)^2)+
      max 0 (0.15135016*(p.box.ql:ℝ)^3*(markEll w x)^3-0.10922534*(p.box.qr:ℝ)*markLeak w x) := by
  obtain ⟨hLen,hSigns,hg,hmk,heW,he1,hgB,hm1⟩ := signed_dual_budgets p hp
  have hfq : (0:ℝ)≤(p.box.ql:ℝ) := by
    simp only [planeOK,Bool.and_eq_true] at hp
    have T : decide (0≤p.box.fl ∧ p.box.fl<p.box.fr ∧ 0≤p.box.ql ∧ p.box.ql<p.box.qr ∧ p.moments.length=8)=true := by tauto
    exact Rat.cast_nonneg.mpr (of_decide_eq_true T).2.2.1
  have hell : 0≤markEll w x := by
    unfold markEll WAvg
    apply sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    change 0≤(if x i≤0.02 then 1-x i else 0)
    split
    · exact sub_nonneg.mpr (hx i).2
    · exact le_rfl
  have Hg : (p.gates.map (fun t => (t.w:ℝ)*(2*(t.a:ℝ)*gAbove w x (t.cut:ℝ)+
         2*(t.b:ℝ)*gBelow w x (t.cut:ℝ)+(t.b:ℝ)^2*aAbove w x (t.cut:ℝ)-(t.a:ℝ)^2-(t.b:ℝ)^2))).sum
      ≤ (0.21496164+0.02162026*(p.endpoints.map (fun t=>(t.w:ℝ))).sum)*P := by
    calc
      _ ≤ (p.gates.map (fun t=>(t.w:ℝ)*P)).sum := by
        apply list_map_le
        intro t ht
        exact mul_le_mul_of_nonneg_left ((gate_support _ _ _ _ _ (hA t ht) (hZ t ht)).trans (hGate t ht)) (hg t ht)
      _ ≤ _ := by rw [List.sum_map_mul_right]; exact mul_le_mul_of_nonneg_right hgB hP
  let cap := max 0 (0.15135016*(p.box.ql:ℝ)^3*(markEll w x)^3-0.10922534*(p.box.qr:ℝ)*markLeak w x)
  have Hm : (p.marks.map (fun t => (t.w:ℝ)*(0.15135016*(p.box.ql:ℝ)^3*
       (3*(t.cut:ℝ)^2*markEll w x-2*(t.cut:ℝ)^3)-0.10922534*(p.box.qr:ℝ)*markLeak w x))).sum≤cap := by
    calc
      _ ≤ (p.marks.map (fun t=>(t.w:ℝ)*cap)).sum := by
        apply list_map_le
        intro t ht
        apply mul_le_mul_of_nonneg_left _ (hmk t ht).1
        have C := cubic_support (markEll w x) (t.cut:ℝ) hell (hmk t ht).2
        have C' := mul_le_mul_of_nonneg_left C
          (mul_nonneg (by norm_num : (0:ℝ)≤0.15135016) (pow_nonneg hfq 3))
        exact (sub_le_sub_right C' _).trans (le_max_right _ _)
      _ ≤ _ := by
        rw [List.sum_map_mul_right]
        exact mul_le_of_le_one_left (le_max_left _ _) hm1
  let W := (p.endpoints.map (fun t=>(t.w:ℝ))).sum
  have FW : 0≤W := list_map_nn _ _ heW
  have He : (p.endpoints.map (fun t => (t.w:ℝ)*(-0.1139108*fChord p w x+0.02868273*
         (2*(t.cut:ℝ)*jMoment w x-(t.cut:ℝ)^2)))).sum
       ≤ W*(-0.1139108*fChord p w x+0.02868273*(jMoment w x)^2) := by
    calc
      _ ≤ (p.endpoints.map (fun t=>(t.w:ℝ)*(-0.1139108*fChord p w x+0.02868273*(jMoment w x)^2))).sum := by
        apply list_map_le
        intro t ht
        exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
          (square_support (jMoment w x) (t.cut:ℝ)) (by norm_num)) _) (heW t ht)
      _ = _ := by rw [List.sum_map_mul_right]
  have Z := actual_second_moment_sign_bound p w x hW hLen hSigns hm he hf hq
  let D := 0.02162026*P-0.1139108*fChord p w x+0.02868273*(jMoment w x)^2
  have E : W*D≤max 0 D := by
    rcases le_total 0 D with h|h
    · rw [max_eq_right h]
      exact mul_le_of_le_one_left h he1
    · rw [max_eq_left h]
      exact mul_nonpos_of_nonneg_of_nonpos FW h
  rw [literal_plane_integral p w x hW]
  dsimp [W,D,cap] at E Hg He Hm ⊢
  nlinarith only [Hg,Hm,He,Z,E]
#print axioms actual_integrated_dual_bound
end FranklV22YZActualSecondPlane
namespace FranklV22YZOriginalGateJensen
open Finset Real FranklV22YZGateEnergy
open scoped BigOperators
theorem perspective_jensen {I : Type*} [Fintype I] (w d b : I→ℝ)
    (hw : ∀ i,0≤w i) (hd : ∀ i,0≤d i) (hz : ∀ i,d i=0→b i=0) :
    (∑ i,w i*b i)^2/(∑ i,w i*d i)≤∑ i,w i*(b i)^2/d i := by
  have A (i : I) : w i*d i*(b i/d i)=w i*b i := by
    by_cases H : d i=0
    · simp [H,hz i H]
    · field_simp [H]
      ring
  have B (i : I) : w i*d i*(b i/d i)^2=w i*(b i)^2/d i := by
    by_cases H : d i=0
    · simp [H]
    · field_simp [H]
      ring
  have C := weighted_sq (univ : Finset I) (fun i=>w i*d i) (fun i=>b i/d i)
    (fun i _=>mul_nonneg (hw i) (hd i))
  simp only [A,B] at C
  obtain H|H := eq_or_lt_of_le (sum_nonneg (fun i _=>mul_nonneg (hw i) (hd i)) : 0≤∑ i,w i*d i)
  · rw [←H, div_zero]
    exact sum_nonneg (fun i _=>div_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (hd i))
  · apply (div_le_iff₀ H).2
    simpa only [mul_comm] using C

theorem actual_gate_jensen {I : Type*} [Fintype I] (w gp gm a : I→ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (ha : ∀ i,a i≤1) (hz : ∀ i,a i=1→gm i=0) :
    (∑ i,w i*gp i)^2+(∑ i,w i*gm i)^2/(1-∑ i,w i*a i)≤
      ∑ i,w i*((gp i)^2+(gm i)^2/(1-a i)) := by
  have H := weighted_sq univ w gp fun i _=>hw i
  rw [hW,one_mul] at H
  have Q := perspective_jensen w (fun i=>1-a i) gm hw
    (fun i=>sub_nonneg.mpr (ha i)) (fun i H=>hz i (by change 1-a i=0 at H; linarith))
  have D : ∑ i,w i*(1-a i)=1-∑ i,w i*a i := by
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib,hW]
  rw [D] at Q
  have M : (∑ i,w i*(gm i)^2/(1-a i))=∑ i,w i*((gm i)^2/(1-a i)) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [M] at Q
  simp_rw [mul_add,sum_add_distrib]
  exact add_le_add H Q
#print axioms actual_gate_jensen
end FranklV22YZOriginalGateJensen
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZBreakpoints
open FranklV22YZOriginalGateJensen
theorem hold_gate_denominator {I : Type*} [Fintype I] (w x : I→ℝ) (t : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    aAbove w x t≤1 ∧ (aAbove w x t=1→gBelow w x t=0) := by
  classical
  let bMass := ∑ i,w i*(if t≤x i then (0:ℝ) else 1)
  have H₀ : 0≤bMass := by unfold bMass; exact sum_nonneg (fun i _=>mul_nonneg (hw i) (by split_ifs <;> norm_num))
  have H₁ : aAbove w x t+bMass≤1 := by
    unfold aAbove WAvg bMass
    rw [←sum_add_distrib]
    apply le_trans _ hW.le
    apply sum_le_sum
    intro i _
    by_cases C : t≤x i
    · simp only [C,if_true,mul_zero,add_zero]
      exact mul_le_of_le_one_right (hw i) (hx i).2
    · simp [C]
  refine ⟨by linarith only [H₀,H₁],?_⟩
  intro Q
  have Z : bMass=0 := by linarith only [H₀,H₁,Q]
  unfold gBelow WAvg
  apply sum_eq_zero
  intro i _
  by_cases C : t≤x i
  · simp [C]
  · have T : w i≤bMass := by
      have H := single_le_sum (s:=univ) (f:=fun j=>w j*(if t≤x j then (0:ℝ) else 1))
         (fun j _=>mul_nonneg (hw j) (by split_ifs <;> norm_num)) (show i∈(Finset.univ:Finset I) by simp)
      simpa only [if_neg C,mul_one] using H
    have U : w i=0 := le_antisymm (by linarith only [T,Z]) (hw i)
    simp [U]
theorem common_gate_dominates_actual_threshold {I C : Type*} [Fintype I] [Fintype C]
    (w : I→ℝ) (x : I→ℝ) (v : C→I→ℝ) (a : C→ℝ) (P t : ℝ)
    (ha : ∀ k,0≤a k) (hA : ∑ k,a k=1) (hv : ∀ k i,0≤v k i)
    (hV : ∀ k,∑ i,v k i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hMix : ∀ i,∑ k,a k*v k i=w i)
    (hP : ∑ k,a k*((gAbove (v k) x t)^2+
       (gBelow (v k) x t)^2/(1-aAbove (v k) x t))≤P) :
    (gAbove w x t)^2+(gBelow w x t)^2/(1-aAbove w x t)≤P := by
  have M (f : I→ℝ) : WAvg w f=∑ k,a k*WAvg (v k) f := by
    unfold WAvg
    simp_rw [mul_sum,←mul_assoc]
    rw [sum_comm]
    simp_rw [←sum_mul,hMix]
  have T := actual_gate_jensen a (fun k=>gAbove (v k) x t) (fun k=>gBelow (v k) x t)
    (fun k=>aAbove (v k) x t) ha hA
    (fun k=>(hold_gate_denominator (v k) x t (hv k) (hV k) hx).1)
    (fun k=>(hold_gate_denominator (v k) x t (hv k) (hV k) hx).2)
  have Q := T.trans hP
  unfold gAbove gBelow aAbove
  rw [M,M,M]
  exact Q
#print axioms common_gate_dominates_actual_threshold
end FranklV22YZActualSecondPlane
