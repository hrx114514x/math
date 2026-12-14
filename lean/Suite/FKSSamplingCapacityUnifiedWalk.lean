import Suite.FKSSamplingCapacityUnifiedWidth
import Suite.FKSSamplingActualCachedOppositeWidth

namespace FKS
set_option maxHeartbeats 3800000
private theorem tracked_pow_mul (x y : ℤ) (a b : ℕ)
    (hx : 0≤x) (hy : 0≤y) (hxa : x≤(2:ℤ)^a) (hyb : y≤(2:ℤ)^b) :
    x*y≤(2:ℤ)^(a+b) := by
  rw [pow_add]
  exact mul_le_mul hxa hyb hy (by positivity)

/-- Outer boundary receiver bounds, including selected ratio, both coefficients,
candidate direction products, and updated coordinates. -/
theorem sampling_tracked_ordinary_opposite_boxes (V E : Type) [Fintype V] [Fintype E]
    (D : ℤ) (n d shell : ℕ) (hD : 0<D) (hd : D≤(2:ℤ)^d) :
    let m := Fintype.card E
    let v := Fintype.card V
    let W := (2:ℤ)^samplingTrackedOrdinaryWidth n m v d shell
    let P := D*(samplingBasicDenominatorBound V E)^m
    let Q := P*(samplingWalkPivotBound (E⊕V) E)^m
    let T := 2*(Q*Q)
    let H := (2*T)^(m+1)
    let S := (2*H)*H
    P≤W ∧ P*P≤W ∧ Q≤W ∧ T≤W ∧ S≤W ∧ 2*S≤W ∧ S*(2*S)≤W ∧ S*T≤W ∧ 2*(Q*(S*T))≤W := by
  intro m v W P Q T H S
  classical
  let p := d+m*samplingDetGridExponent m v
  let q := p+m*(m+samplingDetGridExponent m (m+v))
  let t := 1+2*q
  let h := (1+t)*(m+1)
  let s := 1+2*h
  let U := samplingTrackedOrdinaryWidth n m v d shell
  obtain ⟨hP,hQ,_,_⟩ := sampling_nested_decomposition_numeric_width V E D d hD hd
  change P≤(2:ℤ)^p at hP
  change Q≤(2:ℤ)^q at hQ
  have hP0 : 0≤P := by
    unfold P
    exact mul_nonneg hD.le (pow_nonneg (by have := sampling_basic_denominator_bound_pos (V:=V) (E:=E); omega) _)
  have hQ0 : 0≤Q := by
    unfold Q
    exact mul_nonneg hP0 (pow_nonneg (by exact (zero_le_one' ℤ).trans (le_max_left _ _)) _)
  have hT0 : 0≤T := mul_nonneg (by norm_num) (mul_nonneg hQ0 hQ0)
  have hH0 : 0≤H := pow_nonneg (mul_nonneg (by norm_num) hT0) _
  have hS0 : 0≤S := mul_nonneg (mul_nonneg (by norm_num) hH0) hH0
  have two : (2:ℤ)≤(2:ℤ)^1 := by norm_num
  have hT : T≤(2:ℤ)^t := by
    change 2*(Q*Q)≤_
    have J := tracked_pow_mul 2 (Q*Q) 1 (q+q) (by norm_num)
      (mul_nonneg hQ0 hQ0) two (tracked_pow_mul Q Q q q hQ0 hQ0 hQ hQ)
    rw [show 1+(q+q)=t by unfold t; omega] at J
    exact J
  have hH : H≤(2:ℤ)^h := by
    unfold H h
    rw [pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hT0)
      (tracked_pow_mul 2 T 1 t (by norm_num) hT0 two hT) _
  have hS : S≤(2:ℤ)^s := by
    change (2*H)*H≤_
    have J := tracked_pow_mul (2*H) H (1+h) h (mul_nonneg (by norm_num) hH0) hH0
      (tracked_pow_mul 2 H 1 h (by norm_num) hH0 two hH) hH
    rw [show 1+h+h=s by unfold s; omega] at J
    exact J
  obtain ⟨HQ,HP,_,_,HS,HT,_,_,_⟩ := sampling_tracked_ordinary_caps n m v d shell
  change q≤U at HQ
  change 2*p≤U at HP
  change s+(1+s)≤U at HS
  change 1+q+s+t≤U at HT
  have mono (k : ℕ) (hk : k≤U) : (2:ℤ)^k≤W := pow_le_pow_right₀ (by norm_num) hk
  have H2S := tracked_pow_mul 2 S 1 s (by norm_num) hS0 two hS
  have HST := tracked_pow_mul S T s t hS0 hT0 hS hT
  have HPP := tracked_pow_mul P P p p hP0 hP0 hP hP
  exact ⟨hP.trans (mono _ (by omega)),HPP.trans (mono _ (by omega)),
    hQ.trans (mono _ HQ),hT.trans (mono _ (by omega)),hS.trans (mono _ (by omega)),
    H2S.trans (mono _ (by omega)),
    (tracked_pow_mul S (2*S) s (1+s) hS0 (mul_nonneg (by norm_num) hS0) hS H2S).trans (mono _ HS),
    HST.trans (mono _ (by omega)),
    (tracked_pow_mul 2 (Q*(S*T)) 1 (q+(s+t)) (by norm_num) (mul_nonneg hQ0 (mul_nonneg hS0 hT0)) two
      (tracked_pow_mul Q (S*T) q (s+t) hQ0 (mul_nonneg hS0 hT0) hQ HST)).trans (mono _ (by omega))⟩

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem sampling_actual_tracked_opposite_receivers (ed : E→Finset V)
    (cols : List E) (verts : List V) (hCols : ∀ e,e∈cols) (hNd : cols.Nodup)
    (hVerts : ∀ v,v∈verts) (x : E→ℚ) (D : ℤ) (X : E→ℤ)
    (hD : 0<D) (hX : ∀ e,x e=(X e:ℚ)/(D:ℚ))
    (hne : ∀ e,(ed e).Nonempty) (hx : Feasible ed (fun e=>(x e:ℝ)))
    (n d shell : ℕ) (hd : D≤(2:ℤ)^d) :
    let rows : List (E⊕V) := (cols.map Sum.inl)++(verts.map Sum.inr)
    let A := samplingExecFractionalConstraint ed
    let b : E⊕V→ℚ := samplingExecFractionalRhs
    let W := (2:ℤ)^samplingTrackedOrdinaryWidth n (Fintype.card E) (Fintype.card V) d shell
    ∀ a∈samplingExecDecompositionRootsCached rows cols A b (cols.length+1) x 1,
      ∀ y,samplingExecWalkCached rows cols A b (cols.length+1) a.1=some y →
        let f := samplingGaussianCache cols (fun e=>a.1 e-y e)
        (∀ e,samplingRationalBitsBox W (f e)) ∧
        (∀ r∈samplingBoundaryCandidates rows A b a.1 f,samplingRationalBitsBox W r.2) ∧
        ∀ j u,samplingExecBoundary rows A b a.1 f=some (j,u) → 0<u →
          samplingRationalBitsBox W (1+u) ∧
          samplingRationalBitsBox W (u/(1+u)) ∧
          samplingRationalBitsBox W (1/(1+u)) ∧
          ∀ e,samplingRationalBitsBox W (u*f e) ∧
            samplingRationalBitsBox W (a.1 e+u*f e) := by
  intro rows A b W a ha y hy f
  obtain ⟨_,_,_,HT,HS,H2S,HSS,HST,HQST⟩ :=
    sampling_tracked_ordinary_opposite_boxes V E D n d shell hD hd
  have H := sampling_actual_cached_opposite_boundary_width ed cols verts hCols hNd hVerts
    x D X hD hX hne hx a ha y hy
  refine ⟨fun e=>sampling_rat_box_mono _ (H.1 e) HT,
    fun r hr=>sampling_rat_box_mono _ (H.2.1 r hr) HS,?_⟩
  intro j u hj hu
  obtain ⟨h1,h2,h3,h4⟩ := H.2.2 j u hj hu
  exact ⟨sampling_rat_box_mono _ h1 H2S,sampling_rat_box_mono _ h2 HSS,
    sampling_rat_box_mono _ h3 H2S,fun e=>⟨sampling_rat_box_mono _ (h4 e).1 HST,
      sampling_rat_box_mono _ (h4 e).2 HQST⟩⟩

#print axioms sampling_actual_tracked_opposite_receivers
#print axioms sampling_tracked_ordinary_opposite_boxes
end FKS
