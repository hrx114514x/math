import Suite.FranklV22YZLatePairTailSeries
import Suite.FranklV22YZLateTwoRootPrice
import Suite.FranklV22YZEarlyActualJet

namespace FranklV22YZLateOuterPairBoxes
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateTwoRootPrice (twoBranch)
open FranklV22YZLatePairTailSeries (S29_mixed_kernel_gap)

noncomputable def bend (f g r w : ℝ) := w*f+(1-w)*g+w*(1-w)*r

theorem blend_endpoint_sound {f g r a b w : ℝ} (R : 0≤r) (W : w∈Icc a b) :
    min (bend f g r a) (bend f g r b)≤bend f g r w := by
  by_cases E : a=b
  · obtain rfl := E
    rw [le_antisymm W.2 W.1,min_self]
  · let zetaW := (w-a)/(b-a)
    have h : 0<b-a := sub_pos.mpr (lt_of_le_of_ne (W.1.trans W.2) E)
    have L : 0≤zetaW := div_nonneg (sub_nonneg.mpr W.1) h.le
    have U : zetaW≤1 := (div_le_one h).2 (sub_le_sub_right W.2 _)
    have P : w=(1-zetaW)*a+zetaW*b := by unfold zetaW; field_simp [h.ne']; ring
    calc
      _ = (1-zetaW)*min (bend f g r a) (bend f g r b)+zetaW*min (bend f g r a) (bend f g r b) := by ring
      _ ≤ (1-zetaW)*bend f g r a+zetaW*bend f g r b := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr U))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) L)
      _ ≤ _ := by
        rw [P]
        unfold bend
        nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr U) L)
          (sq_nonneg (b-a))) R]

noncomputable def atomicSite (α γ m k τ δ β η x : ℝ) :=
  α*A0 (x*x)+γ*twoBranch (x/m) (A0 (x*x)-k) τ 0.09 δ m-β*A0 x+η*m/x

noncomputable def twoAtoms (α γ m k τ δ β η extra x y w : ℝ) :=
  α*(w^2*A0 (x*x)+2*w*(1-w)*A0 (x*y)+(1-w)^2*A0 (y*y))+
  γ*(k-τ^2+w*twoBranch (x/m) (A0 (x*x)-k) τ 0.09 δ m+
    (1-w)*twoBranch (y/m) (A0 (y*y)-k) τ 0.09 δ m)-
  β*(w*A0 x+(1-w)*A0 y)-extra+
  η*(m*(w/x+(1-w)/y)-1)

theorem atom_expansion_exact (α γ m k τ δ β η extra x y w : ℝ) :
    twoAtoms α γ m k τ δ β η extra x y w=
      γ*(k-τ^2)-extra-η+
      bend (atomicSite α γ m k τ δ β η x) (atomicSite α γ m k τ δ β η y)
        (α*(2*A0 (x*y)-A0 (x*x)-A0 (y*y))) w := by
  unfold twoAtoms atomicSite bend
  ring

theorem pair_box_through_endpoints {α γ m k τ δ β η extra x y w f g gapL c a b : ℝ}
    (A : 0≤α) (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (Z : w∈Icc a b) (G : 0≤gapL) (Gxy : gapL≤y-x)
    (FX : f≤atomicSite α γ m k τ δ β η x) (FY : g≤atomicSite α γ m k τ δ β η y)
    (C : c≤γ*(k-τ^2)-extra-η) :
    c+min (bend f g (α*gapL^2/2) a) (bend f g (α*gapL^2/2) b)≤
      twoAtoms α γ m k τ δ β η extra x y w := by
  rw [atom_expansion_exact]
  have K := pow_le_pow_left₀ G Gxy 2
  have L : gapL^2/2≤(x-y)^2/2 := by linarith only [K,show (y-x)^2=(x-y)^2 by ring]
  have M := mul_le_mul_of_nonneg_left (L.trans (S29_mixed_kernel_gap X Y)) A
  have N : α*gapL^2/2≤α*(2*A0 (x*y)-A0 (x*x)-A0 (y*y)) := by
    simpa only [mul_div_assoc] using M
  have R : 0≤α*gapL^2/2 := by positivity
  have H := blend_endpoint_sound (f:=f) (g:=g) R Z
  apply add_le_add C
  apply H.trans
  unfold bend
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left FX W.1)
    (mul_le_mul_of_nonneg_left FY (sub_nonneg.mpr W.2)))
    (mul_le_mul_of_nonneg_left N (mul_nonneg W.1 (sub_nonneg.mpr W.2)))

end FranklV22YZLateOuterPairBoxes
#print axioms FranklV22YZLateOuterPairBoxes.pair_box_through_endpoints
