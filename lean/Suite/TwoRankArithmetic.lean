import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic

/-! Exact arithmetic from Section 7 of the two-edge-size manuscript.
This file verifies the parameter certificate; it does not assume or certify
the manuscript's reduction from hypergraph matching to these inequalities. -/
namespace LeanSuite.TwoRank
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def rankVal (k : Nat) : ℚ := (k : ℚ) - 1 + 1 / k
def beta (k : Nat) : ℚ := (k : ℚ)^2 + (k : ℚ) / ((k : ℚ)-1)

def dense (k l : Nat) : Option (ℚ × ℚ) :=
  let vals : List (Nat × Nat) :=
    match k with
    | 3 => [(1900,500),(3200,300)]
    | 4 => [(1120,560),(1300,300),(1600,200),(1900,200)]
    | 5 => [(1017,533),(900,300),(1000,200),(1200,200),(1300,100),(1400,100)]
    | 6 => [(800,300),(800,200),(900,200),(1000,100),(1000,100)]
    | 7 => [(700,300),(700,200),(800,200),(800,100)]
    | 8 => [(700,300),(700,200)]
    | _ => []
  let first := k + (if k ≤ 5 then 2 else 3)
  if l < first then none
  else vals[l-first]?.map (fun (a,b) => ((a : ℚ)/1000,(b : ℚ)/1000))

def Pbound (k l : Nat) (u z : ℚ) : ℚ :=
  let r := rankVal k
  let s := rankVal l
  let d := s-r
  let c₁ := ((k : ℚ)-1)/k
  let c₂ := ((l : ℚ)-1)/l
  let a := c₂/l
  let J := u*z^2*(1-a)+(c₂-2*u*z+u*z^2*(1-2*a))^2/(4*u*z^2*a)
  u*(beta l-beta k)/(r*s)+(J+c₁^3*s/(16*k*d*u))/d

def coarse (k l : Nat) : Bool :=
  let r := rankVal k
  let s := rankVal l
  let d := s-r
  let theta := r/s
  let eta := 1-theta
  let c₁ := ((k : ℚ)-1)/k
  let c₂ := ((l : ℚ)-1)/l
  let c := 1-c₁/d
  let M := 1/c
  let G := 3*M+M^2
  let R := l/s*(M+G*eta)
  let P := theta*G*c₂/(s*c₁)
  let lower := max 0 (max (1/2-P) (max (1-R/k-P) ((R-theta-k*P*eta)/(k*eta-c₁))))
  let upper := (theta+P*eta)/(theta-1/k)-R/((k : ℚ)-2+theta)
  decide (0 < c ∧ c₁ < k*eta ∧ lower ≤ upper)

def OccupancyValue (k l n branch : Nat) (top : Bool)
    (theta c₁ R P Q lam nu a : ℚ) : ℚ :=
  let rho := (P+nu)/c₁+lam
  let y := 1-a
  let v := if top then theta*y else (1:ℚ)/k+(((k:ℚ)-1)/n-1)*a
  let h := 1-l*y
  let cap := if branch=0 then R*a*y+theta*y-v+v/l
    else if branch=1 then R*a*y-((nu-Q)*h+(P+Q)*h*h)/l else 0
  cap-v-rho*n*(y-v)+lam*c₁*y

def clampR (lo hi x : ℚ) : ℚ := max lo (min hi x)

def occupancy (k l : Nat) (lam nu : ℚ) : Bool :=
  let r := rankVal k
  let s := rankVal l
  let d := s-r
  let theta := r/s
  let eta := 1-theta
  let c₁ := ((k:ℚ)-1)/k
  let c₂ := ((l:ℚ)-1)/l
  let c := 1-c₁/d
  let M := 1/c
  let R := l/s*(M+3*M*eta)
  let P := theta*3*M*c₂/s
  let Q := theta*M^2*c₂/s
  let rho := (P+nu)/c₁+lam
  decide (0<c ∧ 0≤lam ∧ Q≤nu ∧ 2≤rho*k ∧ (nu-theta/l)^2 ≤ 4*P*theta/l) &&
  (List.range' 1 k).all (fun n =>
    let hiA : ℚ := if n=k then 1 else n*(theta-1/k)/((k:ℚ)-1-n+n*theta)
    (if n=k then [true] else [true,false]).all (fun top =>
      ([0,1,2] : List Nat).all (fun branch =>
        let lo := if branch=0 then 0 else c₂
        let hi := if branch=0 then min hiA c₂ else hiA
        let f := OccupancyValue k l n branch top theta c₁ R P Q lam nu
        let curve := if branch=0 then R else if branch=1 then R+l*(P+Q) else 0
        if hi < lo then true
        else if curve = 0 then decide (f lo ≤ 0 ∧ f hi ≤ 0)
        else decide (0 < curve ∧ f (clampR lo hi ((f 1 - f 0 + curve)/(2*curve))) ≤ 0))))

/-- Codes 0 = single, 1 = path, 2 = coarse, 3 = occupancy.
None indicates a missing or failed check, not a default passing case. -/
def cert (k l : Nat) : Option Nat :=
  let r := rankVal k
  let s := rankVal l
  let d := s-r
  let c₁ := ((k : ℚ)-1)/k
  let u := max 1 (max (2*l*d/beta k) (l*(2*s-r)/beta l))
  if r/s ≤ (1:ℚ)/k then some 0
  else if 1-c₁/d ≤ 0 then none
  else if l≤k+3 ∧ (Pbound k l u (23/50) < 1 ∨ Pbound k l (max u (4/3)) (1/2) < 1)
       then some 1
  else if coarse k l then some 2
  else match dense k l with
    | none => none
    | some (lam,nu) => if occupancy k l lam nu then some 3 else none

def pairs : List (Nat × Nat) :=
  (List.range' 2 38).flatMap (fun k =>
    (List.range' (k+2) (k*k+1-(k+2))).map (fun l => (k,l)))

def classes : List (Option Nat) := pairs.map (fun (k,l) => cert k l)

theorem finite_table :
    pairs.length = 19722 ∧ classes.all Option.isSome = true ∧
    classes.count (some 0) = 741 ∧ classes.count (some 1) = 65 ∧
    classes.count (some 2) = 18893 ∧ classes.count (some 3) = 23 := by
  native_decide

theorem pair_in (k l : Nat) (hk : 2 ≤ k) (hk' : k ≤ 39)
    (hl : k+2 ≤ l) (hl' : l ≤ k*k) : (k,l) ∈ pairs := by
  apply List.mem_flatMap.mpr
  refine ⟨k, List.mem_range'_1.2 (by omega), ?_⟩
  exact List.mem_map.mpr ⟨l, List.mem_range'_1.2 (by omega), rfl⟩

/-- The finite certificate never silently falls back to a passing branch. -/
theorem all_pairs_covered (k l : Nat) (hk : 2 ≤ k) (hk' : k ≤ 39)
    (hl : k+2 ≤ l) (hl' : l ≤ k*k) : (cert k l).isSome = true := by
  apply List.all_eq_true.mp finite_table.2.1
  exact List.mem_map.mpr ⟨(k,l), pair_in k l hk hk' hl hl', rfl⟩

/-- Concave quadratic maximization on a closed interval, using the clipped
stationary point. This justifies checking a point rather than sampling. -/
theorem quadratic_interval {lo hi x c b d : ℝ} (hc : 0 < c)
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    let t := b/(2*c);
    let m := max lo (min hi t);
    (-c)*x^2 + b*x+d ≤ (-c)*m^2+b*m+d := by
  dsimp only
  let t := b/(2*c)
  have hb : b = 2*c*t := by
    dsimp [t]
    field_simp [ne_of_gt hc] <;> ring
  let m := max lo (min hi t)
  change -c*x^2 + b*x+d ≤ -c*m^2+b*m+d
  have hdist : (m-t)^2 ≤ (x-t)^2 := by
    by_cases hlt : t < lo
    · have he : m = lo := by
        dsimp [m]
        rw [min_eq_right (le_trans hlt.le (le_trans hlo hhi)), max_eq_left hlt.le]
      rw [he]
      nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ x+lo-2*t by linarith)]
    · by_cases hgt : hi < t
      · have he : m = hi := by
          dsimp [m]
          rw [min_eq_left hgt.le, max_eq_right (le_trans hlo hhi)]
        rw [he]
        nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 2*t-x-hi by linarith)]
      · have h₁ : lo ≤ t := le_of_not_gt hlt
        have h₂ : t ≤ hi := le_of_not_gt hgt
        have he : m = t := by dsimp [m]; rw [min_eq_right h₂, max_eq_right h₁]
        rw [he, sub_self, zero_pow (by norm_num : (2 : Nat) ≠ 0)]
        exact sq_nonneg _
  have h := mul_le_mul_of_nonneg_left hdist hc.le
  calc
    _ = -(c*(x-t)^2)+c*t^2+d := by rw [hb]; ring
    _ ≤ -(c*(m-t)^2)+c*t^2+d := by linarith
    _ = _ := by rw [hb]; ring

/-- Affine branches are certified by their two endpoints. -/
theorem affine_interval {lo hi x b d : ℝ} (hlo : lo≤x) (hhi : x≤hi)
    (ha : b*lo+d≤0) (hb : b*hi+d≤0) : b*x+d≤0 := by
  by_cases h : 0 ≤ b
  · linarith [mul_le_mul_of_nonneg_left hhi h]
  · linarith [mul_le_mul_of_nonpos_left hlo (le_of_not_ge h)]

#print axioms all_pairs_covered
#print axioms quadratic_interval

end LeanSuite.TwoRank
