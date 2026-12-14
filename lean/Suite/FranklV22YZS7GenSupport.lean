import Suite.FranklV22YZS7NormalizedCells
import Suite.FranklV22YZS7MixSupport
namespace FranklV22YZS7GenSupport
open Real Set Finset FranklV22YZS7Ledger FranklV22YZAdaptiveSecondTier
open FranklV22YZS7MixSupport
def coeffUpdate (p : PlaneTile) (s : ℚ×ℚ) (v : ℕ×ℚ) : ℚ×ℚ :=
  if v.1=0 then (s.1+v.2,s.2+v.2) else
    let z := officialParams[v.1-1]!
    (s.1+v.2*FranklV22YZS7NormalizedCells.d₁ z/sqrtU (1-p.left),
      s.2+v.2*FranklV22YZS7NormalizedCells.d₂ z)
private def value (s : ℚ×ℚ) (U V : ℝ) : ℝ := (s.1:ℝ)*U+(s.2:ℝ)*V

private theorem rational_direction_cast (z : ℚ) :
    (FranklV22YZS7NormalizedCells.d₁ z:ℝ)=FranklV22YZS7Net.d₁ (z:ℝ) ∧
    (FranklV22YZS7NormalizedCells.d₂ z:ℝ)=FranklV22YZS7Net.d₂ (z:ℝ) := by
  unfold FranklV22YZS7NormalizedCells.d₁ FranklV22YZS7NormalizedCells.d₂
    FranklV22YZS7Net.d₁ FranklV22YZS7Net.d₂
  push_cast
  exact ⟨rfl,rfl⟩

private theorem atom_bound (p : PlaneTile) (s : ℚ×ℚ) (i : ℕ) (w : ℚ)
    (U V a P : ℝ) (hw : 0≤w)
    (hU : 0≤U) (hV : 0≤V) (ha : a<1) (hD : sqrt (1-a)≤(sqrtU (1-p.left):ℝ))
    (hO : U+V≤sqrt P) (hP : V^2+U^2/(1-a)≤P)
    (hi : i≠0 → (officialParams[i-1]!:ℝ)∈Icc (0:ℝ) 1) :
    value (coeffUpdate p s (i,w)) U V≤value s U V+(w:ℝ)*sqrt P := by
  by_cases H : i=0
  · simp only [coeffUpdate,H,Prod.fst,Prod.snd,if_pos,value,Rat.cast_add]
    have T := mul_le_mul_of_nonneg_left hO (Rat.cast_nonneg.mpr hw)
    nlinarith only [T]
  · simp only [coeffUpdate,H,Prod.fst,Prod.snd,if_neg,value]
    push_cast
    let z := officialParams[i-1]!
    have K := rational_direction_cast z
    have J := (exact_perspective_support U V a (sqrtU (1-p.left):ℝ) (z:ℝ) hU hV ha hD (hi H)).trans (sqrt_le_sqrt hP)
    have T := mul_le_mul_of_nonneg_left J (Rat.cast_nonneg.mpr hw)
    change ((s.1:ℝ)+(w:ℝ)*(FranklV22YZS7NormalizedCells.d₁ z:ℝ)/(sqrtU (1-p.left):ℝ))*U+
      ((s.2:ℝ)+(w:ℝ)*(FranklV22YZS7NormalizedCells.d₂ z:ℝ))*V ≤
      (s.1:ℝ)*U+(s.2:ℝ)*V+(w:ℝ)*sqrt P
    rw [K.1,K.2]
    linarith only [T,show
      ((s.1:ℝ)+(w:ℝ)*FranklV22YZS7Net.d₁ (z:ℝ)/(sqrtU (1-p.left):ℝ))*U+
        ((s.2:ℝ)+(w:ℝ)*FranklV22YZS7Net.d₂ (z:ℝ))*V =
      (s.1:ℝ)*U+(s.2:ℝ)*V+(w:ℝ)*
        (FranklV22YZS7Net.d₁ (z:ℝ)/(sqrtU (1-p.left):ℝ)*U+FranklV22YZS7Net.d₂ (z:ℝ)*V) by ring]
private theorem foldBound (p : PlaneTile) (U V M : ℝ) (xs : List (ℕ×ℚ))
    (h : ∀ y ∈ xs, ∀ s, value (coeffUpdate p s y) U V≤value s U V+(y.2:ℝ)*M)
    (acc : ℚ×ℚ) :
    value (xs.foldl (coeffUpdate p) acc) U V≤value acc U V+((xs.map Prod.snd).sum:ℝ)*M := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    have T := ih (fun z hz s=>h z (List.mem_cons_of_mem _ hz) s) (coeffUpdate p acc y)
    have W := h y (by simp) acc
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,Rat.cast_add]
    nlinarith only [T,W]
theorem tile_perspective_mixture_bound (p : PlaneTile) (U V a P : ℝ)
    (hU : 0≤U) (hV : 0≤V) (ha : a<1) (hD : sqrt (1-a)≤(sqrtU (1-p.left):ℝ))
    (hO : U+V≤sqrt P) (hP : V^2+U^2/(1-a)≤P)
    (hw : ∀ y ∈ p.weights,0≤y.2)
    (hZ : ∀ y ∈ p.weights,y.1≠0 → (officialParams[y.1-1]!:ℝ)∈Icc (0:ℝ) 1)
    (hSum : (p.weights.map Prod.snd).sum=1) :
    ((FranklV22YZS7NormalizedCells.tileSupport p).1:ℝ)*U+
      ((FranklV22YZS7NormalizedCells.tileSupport p).2:ℝ)*V≤sqrt P := by
  have Q := foldBound p U V (sqrt P) p.weights (fun y hy s=>
    atom_bound p s y.1 y.2 U V a P (hw y hy) hU hV ha hD hO hP (hZ y hy)) (0,0)
  change value (FranklV22YZS7NormalizedCells.tileSupport p) U V≤_ at Q
  rw [hSum] at Q
  simpa only [value,Prod.fst,Prod.snd,Rat.cast_zero,Rat.cast_one,zero_mul,zero_add,one_mul] using Q
#print axioms tile_perspective_mixture_bound
end FranklV22YZS7GenSupport
