import Suite.FranklS31RowFourRegrouped

namespace FranklS31RowFourCached
open Set FranklS31Directed
open FranklS31RowFourRegrouped
open FranklS31RowFourWide (R)
open FranklS31ActualSmallTail FranklS31TailNumerics FranklS31SevenSingleton
open FranklS31TwoRateWeight FranklS31OriginalDebitDifference
open FranklS31InsideFittedBand (fixedE βE centerQ)
open FranklS31TightRowOne (E C a0 z)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def fixedPart : E := fixedE 3+βE*a0 (.coord 0)
def fixedCache (q : ℚ) : Bool × Box := fixedPart.intervalFast (env q 0 0 0 0)
def scaleCache : Bool × Box := z.intervalFast (env 0 0 0 0 0)

def packed : E :=
  let F := (.coord 0 : E)
  let sx := (.coord 1 : E)
  let sy := (.coord 2 : E)
  let w := (.coord 3 : E)
  let g := (.coord 4 : E)
  let Z := (.coord 5 : E)
  Z*(F+sy+w*(sx-sy+(1-w)*g)-C 0.00000001)

def records {T : Type*} (F sx sy w g Z : T) : ℕ → T
  | 0 => F | 1 => sx | 2 => sy | 3 => w | 4 => g | _ => Z

theorem packed_is_regrouped (q x y : ℝ) :
    packed.real (records (fixedPart.real (R q 0 0))
      (sxE.real (R 0 x y)) (syE.real (R 0 x y)) (wE.real (R q x y))
      (gE.real (R 0 x y)) (z.real (R 0 0 0))) =
      regroupedStress.real (R q x y) := by
  have hF : fixedPart.real (R q 0 0) = fixedPart.real (R q x y) := rfl
  have hX : sxE.real (R 0 x y)=sxE.real (R q x y) := rfl
  have hY : syE.real (R 0 x y)=syE.real (R q x y) := rfl
  have hG : gE.real (R 0 x y)=gE.real (R q x y) := rfl
  have hZ : z.real (R 0 0 0)=z.real (R q x y) := rfl
  rw [hF,hX,hY,hG,hZ]
  rfl

def checkedLeaf (p : ℚ) (F Z X Y G : Box) (a b c d : ℚ) : Bool :=
  let W := wE.intervalFast (env p a b c d)
  let T := packed.intervalFast (records F X Y W.2 G Z)
  W.1 && T.1 && decide ((0.01672:ℚ)≤T.2.lo)

def both (FL FR Z : Box) (a b c d : ℚ) : Bool :=
  let ρ := env 0 a b c d
  let X := sxE.intervalFast ρ
  let Y := syE.intervalFast ρ
  let G := gE.intervalFast ρ
  let Bx := (tailBranch (3:Fin 7) (.coord 1)).intervalFast ρ
  let By := (tailBranch (3:Fin 7) (.coord 2)).intervalFast ρ
  X.1 && Y.1 && G.1 && Bx.1 && By.1 && decide (Bx.2.hi<0 ∧ By.2.hi<0) &&
    checkedLeaf 0.85248 FL Z X.2 Y.2 G.2 a b c d &&
    checkedLeaf 0.8556 FR Z X.2 Y.2 G.2 a b c d

def go (FL FR Z : Box) (a b c d : ℚ) : ℕ→Bool
  | 0 => both FL FR Z a b c d
  | n+1 => if both FL FR Z a b c d then true else
    if d-c≤b-a then go FL FR Z a (mid a b) c d n && go FL FR Z (mid a b) b c d n
    else go FL FR Z a b c (mid c d) n && go FL FR Z a b (mid c d) d n

def adaptiveCached (a b c d : ℚ) (n : ℕ) : Bool :=
  let FL := fixedCache 0.85248
  let FR := fixedCache 0.8556
  let Z := scaleCache
  (FL.1 && FR.1 && Z.1) && go FL.2 FR.2 Z.2 a b c d n

private theorem my_env_sound (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ)) :
    ∀ i,(env p a b c d i).Holds (R p x y i) := by
  intro i
  rcases i with _|i
  · exact holds_point p
  rcases i with _|i
  · exact hx
  rcases i with _|i
  · exact hy
  · change (Box.point (0:ℚ)).Holds (0:ℝ)
    simpa only [Rat.cast_zero] using holds_point (0:ℚ)

theorem leaf_sound (p : ℚ) {F Z X Y G : Box} {a b c d : ℚ} {x y : ℝ}
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hF : F.Holds (fixedPart.real (R p 0 0))) (hZ : Z.Holds (z.real (R 0 0 0)))
    (hX : X.Holds (sxE.real (R 0 x y))) (hY : Y.Holds (syE.real (R 0 x y)))
    (hG : G.Holds (gE.real (R 0 x y)))
    (bx : branchR (3:Fin 7) x<0) (byy : branchR (3:Fin 7) y<0)
    (H : checkedLeaf p F Z X Y G a b c d=true) :
    (0.01672:ℝ)≤actualPair (3:Fin 7) (p:ℝ) x y := by
  simp only [checkedLeaf,Bool.and_eq_true,decide_eq_true_eq] at H
  obtain ⟨⟨hw,ht⟩,floor⟩ := H
  have hW := intervalFast_sound wE _ _ (my_env_sound p hx hy) hw
  have hc : ∀ i,(records F X Y (wE.intervalFast (env p a b c d)).2 G Z i).Holds
      (records (fixedPart.real (R p 0 0)) (sxE.real (R 0 x y)) (syE.real (R 0 x y))
        (wE.real (R p x y)) (gE.real (R 0 x y)) (z.real (R 0 0 0)) i) := by
    intro i
    rcases i with _|i
    · exact hF
    rcases i with _|i
    · exact hX
    rcases i with _|i
    · exact hY
    rcases i with _|i
    · exact hW
    rcases i with _|i
    · exact hG
    · exact hZ
  have hT := (intervalFast_sound packed _ _ hc ht).1
  rw [packed_is_regrouped] at hT
  have leFloor := (Rat.cast_le (K:=ℝ)).2 floor
  norm_num at leFloor ⊢
  exact (leFloor.trans hT).trans (regroupedStress_le_actual p x y bx byy)

theorem both_extrema {FL FR Z : Box} {a b c d : ℚ} {x y : ℝ}
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (fL : FL.Holds (fixedPart.real (R (0.85248:ℚ) 0 0)))
    (fR : FR.Holds (fixedPart.real (R (0.8556:ℚ) 0 0)))
    (hz : Z.Holds (z.real (R 0 0 0)))
    (H : both FL FR Z a b c d=true) :
    (0.01672:ℝ)≤actualPair (3:Fin 7) ((0.85248:ℚ):ℝ) x y ∧
      (0.01672:ℝ)≤actualPair (3:Fin 7) ((0.8556:ℚ):ℝ) x y := by
  simp only [both,Bool.and_eq_true,decide_eq_true_eq] at H
  rcases H with ⟨⟨⟨⟨⟨⟨⟨hX,hY⟩,hG⟩,hBx⟩,hBy⟩,sx,sy⟩,L⟩,U⟩
  have E := my_env_sound 0 hx hy
  have Xt := intervalFast_sound sxE _ _ E hX
  have Yt := intervalFast_sound syE _ _ E hY
  have Gt := intervalFast_sound gE _ _ E hG
  have bx : branchR (3:Fin 7) x<0 := by
    change (tailBranch (3:Fin 7) (.coord 1)).real (R (0:ℚ) x y)<0
    exact (intervalFast_sound (tailBranch (3:Fin 7) (.coord 1)) _ _ E hBx).2.trans_lt (Rat.cast_lt_zero.mpr sx)
  have byy : branchR (3:Fin 7) y<0 := by
    change (tailBranch (3:Fin 7) (.coord 2)).real (R (0:ℚ) x y)<0
    exact (intervalFast_sound (tailBranch (3:Fin 7) (.coord 2)) _ _ E hBy).2.trans_lt (Rat.cast_lt_zero.mpr sy)
  exact ⟨leaf_sound 0.85248 hx hy fL hz Xt Yt Gt bx byy L,
    leaf_sound 0.8556 hx hy fR hz Xt Yt Gt bx byy U⟩

theorem go_extrema (n : ℕ) {FL FR Z : Box} {a b c d : ℚ} {x y : ℝ}
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (fL : FL.Holds (fixedPart.real (R (0.85248:ℚ) 0 0)))
    (fR : FR.Holds (fixedPart.real (R (0.8556:ℚ) 0 0)))
    (hz : Z.Holds (z.real (R 0 0 0)))
    (H : go FL FR Z a b c d n=true) :
    (0.01672:ℝ)≤actualPair (3:Fin 7) ((0.85248:ℚ):ℝ) x y ∧
      (0.01672:ℝ)≤actualPair (3:Fin 7) ((0.8556:ℚ):ℝ) x y := by
  have hm (a b : ℚ) (x : ℝ) (h : x∈Icc (a:ℝ) (b:ℝ)) :
        (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
    unfold mid
    constructor <;> push_cast <;> linarith only [h.1,h.2]
  induction n generalizing a b c d with
  | zero => exact both_extrema hx hy fL fR hz H
  | succ n ih =>
    by_cases C : both FL FR Z a b c d=true
    · exact both_extrema hx hy fL fR hz C
    · by_cases S : d-c≤b-a
      · simp only [go,if_neg C,if_pos S,Bool.and_eq_true] at H
        rcases le_total x (mid a b:ℝ) with L|U
        · exact ih ⟨hx.1,L⟩ hy H.1
        · exact ih ⟨U,hx.2⟩ hy H.2
      · simp only [go,if_neg C,if_neg S,Bool.and_eq_true] at H
        rcases le_total y (mid c d:ℝ) with L|U
        · exact ih hx ⟨hy.1,L⟩ H.1
        · exact ih hx ⟨U,hy.2⟩ H.2

theorem cached_sound (n : ℕ) {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (H : adaptiveCached a b c d n=true) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  simp only [adaptiveCached,Bool.and_eq_true] at H
  rcases H with ⟨⟨⟨fL,fR⟩,zC⟩,proof⟩
  have hz0 : (0:ℝ)∈Icc ((0:ℚ):ℝ) ((0:ℚ):ℝ) := by simp
  have fL' := intervalFast_sound fixedPart _ _ (my_env_sound 0.85248 hz0 hz0) fL
  have fR' := intervalFast_sound fixedPart _ _ (my_env_sound 0.8556 hz0 hz0) fR
  have z' := intervalFast_sound z _ _ (my_env_sound 0 hz0 hz0) zC
  have ⟨HL,HR⟩ := go_extrema n hx hy fL' fR' z' proof
  let Z := constR z
  have hz : 0<Z := by change 0<z.real (tailEnv 0); rw [FranklS31InsideFittedBand.mass_eval]; norm_num
  let p (u : ℝ) := rowPair x y (constR (fixedE (3:Fin 7))) (constR βE)
    (actualSite (3:Fin 7) x) (actualSite (3:Fin 7) y) (centerQ (3:Fin 7)) (stripe (3:Fin 7)).ξ u
  have floorAt (u : ℝ) (h : (0.01672:ℝ)≤actualPair (3:Fin 7) u x y) :
      (0.01672:ℝ)/Z≤p u := by
    apply (div_le_iff₀ hz).2
    change (0.01672:ℝ)≤Z*p u at h
    linarith only [h]
  have hL := floorAt 0.85248 (by convert HL using 1)
  have hR := floorAt 0.8556 (by convert HR using 1)
  have hxy : x<y := hx.2.trans_lt (sep.trans_le hy.1)
  have xI : x∈Ioc (0:ℝ) 1 := ⟨apos.trans_le hx.1,hxy.le.trans (hy.2.trans done.le)⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨xI.1.trans hxy,hy.2.trans done.le⟩
  have L := pair_q_endpoint_floor xI yI hxy (by norm_num [Set.mem_Ioc])
    (by norm_num [Set.mem_Ioc]) hq hL hR
  have S : (0.01672:ℝ)≤actualPair (3:Fin 7) q x y := by
    have E := (div_le_iff₀ hz).1 L
    change (0.01672:ℝ)≤Z*p q
    linarith only [E]
  linarith only [S,actual_row_four_debit_upper]

theorem cached_intermediate_certificate :
    adaptiveCached 0.057 0.070 0.963 0.978 10=true := by native_decide

theorem actual_row_four_cached_intermediate {x y q : ℝ}
    (hx : x∈Icc (0.057:ℝ) 0.070) (hy : y∈Icc (0.963:ℝ) 0.978)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  have xx : x∈Icc ((0.057:ℚ):ℝ) ((0.070:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.963:ℚ):ℝ) ((0.978:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact cached_sound 10 (by norm_num) (by norm_num) (by norm_num) xx yy hq cached_intermediate_certificate

#print axioms actual_row_four_cached_intermediate

end
end FranklS31RowFourCached
#print axioms FranklS31RowFourCached.packed_is_regrouped
#print axioms FranklS31RowFourCached.cached_sound
