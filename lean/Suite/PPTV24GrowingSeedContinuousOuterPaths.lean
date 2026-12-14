import Suite.PPTV24GrowingSeedConvexOuterRoots
import Suite.PPTV24GrowingSeedContinuousMonotoneRoot
namespace LeanSuite.PPTSlot
open Set
noncomputable section
set_option maxHeartbeats 1200000

theorem seed_real_continuous_outer_root_paths (F : ℝ→ℝ→ℝ) (A r H : ℝ)
    (A0 : 0≤A) (Ar : A<r) (H0 : 0≤H)
    (fc : ContinuousOn (fun x : ℝ×ℝ=>F x.1 x.2) (Icc 0 A ×ˢ Icc (-r) r))
    (cv : ∀ a∈Icc (0:ℝ) A,StrictConvexOn ℝ (Icc (-r) r) (F a))
    (F0 : ∀ a∈Icc (0:ℝ) A,F a 0=0)
    (Fa : ∀ a∈Icc (0:ℝ) A,F a a=0)
    (stat : HasDerivAt (F 0) 0 0)
    (lo : ∀ a∈Icc (0:ℝ) A,H≤F a (-r)) (hi : ∀ a∈Icc (0:ℝ) A,H≤F a r) :
    let S : Set (ℝ×ℝ) := Icc 0 A ×ˢ Icc 0 H
    ∃ L R : ℝ×ℝ→ℝ, ContinuousOn L S ∧ ContinuousOn R S ∧
      (∀ x∈S,L x∈Icc (-r) 0∧R x∈Icc x.1 r∧F x.1 (L x)=x.2∧F x.1 (R x)=x.2) ∧
      ∀ a∈Icc (0:ℝ) A, L (a,0)=0 ∧ R (a,0)=a := by
  classical
  dsimp only
  let S := (Icc (0:ℝ) A) ×ˢ (Icc (0:ℝ) H)
  have r0 : 0<r := A0.trans_lt Ar
  have rr (a : ℝ) (ha : a∈Icc (0:ℝ) A) : a<r := ha.2.trans_lt Ar
  have C (a : ℝ) (ha : a∈Icc (0:ℝ) A) : ContinuousOn (F a) (Icc (-r) r) := by
    exact fc.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx=>⟨ha,hx⟩)
  have ex (x : ℝ×ℝ) (hx : x∈S) :=
    seed_real_convex_outer_structure (F x.1) r x.1 x.2 hx.1.1 (rr _ hx.1)
      hx.2.1 (C _ hx.1) (cv _ hx.1) (F0 _ hx.1) (Fa _ hx.1)
        (fun h=>h ▸ stat) (hx.2.2.trans (lo _ hx.1)) (hx.2.2.trans (hi _ hx.1))
  let L (x : ℝ×ℝ) := if hx : x∈S then Classical.choose (ex x hx).2.2.1 else 0
  let R (x : ℝ×ℝ) := if hx : x∈S then Classical.choose (ex x hx).2.2.2 else 0
  have lP (x : ℝ×ℝ) (hx : x∈S) : L x∈Icc (-r) 0 ∧ F x.1 (L x)=x.2 := by
    simp only [L,dif_pos hx]
    exact (Classical.choose_spec (ex x hx).2.2.1).1
  have rP (x : ℝ×ℝ) (hx : x∈S) : R x∈Icc x.1 r ∧ F x.1 (R x)=x.2 := by
    simp only [R,dif_pos hx]
    exact (Classical.choose_spec (ex x hx).2.2.2).1
  have lc : ContinuousOn L S := by
    apply seed_continuous_monotone_root S (fun x y=>-F x.1 y) (fun x=>-x.2) L (-r) 0
    · intro y hy
      have C : ContinuousOn (fun x : ℝ×ℝ=>F x.1 y) S :=
        fc.comp (continuous_fst.prodMk continuous_const).continuousOn (fun x hx=>⟨hx.1,⟨hy.1,hy.2.trans r0.le⟩⟩)
      exact C.neg
    · exact continuous_snd.neg.continuousOn
    · intro x hx y hy z hz yz
      exact neg_lt_neg ((ex x hx).1 hy hz yz)
    · exact fun x hx=>(lP x hx).1
    · intro x hx
      rw [(lP x hx).2]
  let V (x : ℝ×ℝ) := (R x-x.1)/(r-x.1)
  have Vbounds (x : ℝ×ℝ) (hx : x∈S) : V x∈Icc (0:ℝ) 1 := by
    have rP' := (rP x hx).1
    have pos : 0<r-x.1 := sub_pos.mpr (rr _ hx.1)
    exact ⟨div_nonneg (sub_nonneg.mpr rP'.1) pos.le,
      (div_le_one pos).mpr (by linarith [rP'.2])⟩
  have E (x : ℝ×ℝ) (hx : x∈S) : x.1+(r-x.1)*V x=R x := by
    have pos : r-x.1≠0 := (sub_pos.mpr (rr _ hx.1)).ne'
    dsimp [V]
    rw [←mul_div_assoc,mul_comm (r-x.1) _,mul_div_cancel_right₀ _ pos]
    ring
  let P (x : ℝ×ℝ) (y : ℝ) := F x.1 (x.1+(r-x.1)*y)
  have rng (x : ℝ×ℝ) (hx : x∈S) (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      x.1+(r-x.1)*y∈Icc x.1 r := by
    have hp := sub_nonneg.mpr (rr _ hx.1).le
    refine ⟨le_add_of_nonneg_right (mul_nonneg hp hy.1),?_⟩
    have h := mul_le_mul_of_nonneg_left hy.2 hp
    linarith
  have vc : ContinuousOn V S := by
    apply seed_continuous_monotone_root S P Prod.snd V 0 1
    · intro y hy
      have J : Continuous (fun x : ℝ×ℝ=>(x.1,x.1+(r-x.1)*y)) := by fun_prop
      apply fc.comp J.continuousOn
      intro x hx
      have lower : -r≤x.1 := (neg_nonpos.mpr r0.le).trans hx.1.1
      exact ⟨hx.1,⟨lower.trans (rng x hx y hy).1,(rng x hx y hy).2⟩⟩
    · exact continuous_snd.continuousOn
    · intro x hx y hy z hz yz
      apply (ex x hx).2.1 (rng x hx y hy) (rng x hx z hz)
      exact add_lt_add_left (mul_lt_mul_of_pos_left yz (sub_pos.mpr (rr _ hx.1))) _
    · exact Vbounds
    · intro x hx
      change F x.1 (x.1+(r-x.1)*V x)=x.2
      rw [E x hx]
      exact (rP x hx).2
  have rc : ContinuousOn R S := by
    have c : ContinuousOn (fun x : ℝ×ℝ=>x.1+(r-x.1)*V x) S := by fun_prop
    exact c.congr (fun x hx=> (E x hx).symm)
  refine ⟨L,R,lc,rc,fun x hx=>⟨(lP x hx).1,(rP x hx).1,(lP x hx).2,(rP x hx).2⟩,?_⟩
  intro a ha
  have hS : (a,0)∈S := ⟨ha,⟨le_rfl,H0⟩⟩
  have L0 := (Classical.choose_spec (ex (a,0) hS).2.2.1).2 0
    ⟨⟨by linarith,le_rfl⟩,F0 _ ha⟩
  have R0 := (Classical.choose_spec (ex (a,0) hS).2.2.2).2 a
    ⟨⟨le_rfl,(rr _ ha).le⟩,Fa _ ha⟩
  simpa only [L,R,dif_pos hS] using And.intro L0.symm R0.symm

#print axioms seed_real_continuous_outer_root_paths
end
end LeanSuite.PPTSlot
