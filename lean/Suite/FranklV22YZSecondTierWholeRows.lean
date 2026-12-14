import Suite.FranklV22YZClosedRateCell
namespace FranklV22YZSecondTierWholeRows
open Set Real FranklV22ShiftEntropyConcave
open FranklV22YZBreakpoints FranklV22YZClosedRateCell
open FranklV22YZSecondTierPlaneSigns FranklV22YZSecondTierBreakpoints
def selectedPlanes : List Plane := officialPackedRows.take 13 ++ (officialPackedRows.drop 119).take 5
structure Tagged where
  C : Cell
  mid : ℚ
def blocks : List Tagged := [
⟨⟨0,0.02,0.989982481,1.000000002,0,0.059409921,0,0.313111985⟩,0.01⟩,
⟨⟨0.02,0.14,0.928887285,0.989982512,0.059409916,0.310609527,0.290368104,0.629971601⟩,0.08⟩,
⟨⟨0.14,0.26,0.865200147,0.92888729,0.310609522,0.497379312,0.547423946,0.702017772⟩,0.2⟩,
⟨⟨0.26,0.38,0.797406111,0.865200152,0.497379307,0.642550433,0.596066511,0.701004606⟩,0.32⟩,
⟨⟨0.38,0.5,0.723358929,0.797406116,0.642550428,0.749890091,0.576222232,0.655554159⟩,0.44⟩,
⟨⟨0.5,0.55,0.689915565,0.723358934,0.749890086,0.782922533,0.556473237,0.588705014⟩,0.525⟩,
⟨⟨0.55,0.59,0.661734856,0.68991557,0.782922528,0.803904551,0.526794079,0.556473242⟩,0.5700000000000001⟩,
⟨⟨0.59,0.62,0.639618128,0.661734861,0.803904546,0.816196739,0.502338895,0.526794084⟩,0.605⟩,
⟨⟨0.62,0.66,0.608588396,0.639618133,0.816196734,0.827544184,0.46685336,0.5023389⟩,0.64⟩,
⟨⟨0.66,0.69,0.583960128,0.608588401,0.827544179,0.831867976,0.438088123,0.466853365⟩,0.675⟩,
⟨⟨0.69,0.708,0.56853535,0.583960133,0.831867971,0.833066626,0.419938521,0.438088128⟩,0.699⟩,
⟨⟨0.708,0.76225,0.518472195,0.568535355,0.82459625,0.832552695,0.361108478,0.419938526⟩,0.735125⟩,
⟨⟨0.76225,0.8165,0.461313344,0.5184722,0.797815953,0.824596255,0.295748205,0.361108483⟩,0.7893749999999999⟩,
⟨⟨0.8165,0.87075,0.393271073,0.461313349,0.743733503,0.797815958,0.223060271,0.29574821⟩,0.8436250000000001⟩,
⟨⟨0.87075,0.925,0.305746631,0.393271078,0.642515813,0.743733508,0.141346503,0.223060276⟩,0.897875⟩,
⟨⟨0.925,0.9625,0.220399403,0.305746636,0.512676502,0.642515818,0.077439318,0.141346508⟩,0.9437500000000001⟩,
⟨⟨0.9625,1,0,0.220399409,0,0.512676507,0,0.077439323⟩,0.98125⟩
]
def boundScore (C : Cell) (c : Coeff) : ℚ :=
  c.k+productLower c.lx C.l C.r + productLower c.e (hlo C.l C.r) (hhi C.l C.r) +
    productLower c.f (C.l*C.nlo) (C.r*C.nhi)+productLower c.g C.glo C.ghi+productLower c.z C.zlo C.zhi
def hits (plane : Plane) (a : Tagged) : Prop :=
  a.C.Valid ∧ a.C.l<a.mid ∧ a.mid<a.C.r ∧
  (rowCuts plane).all (fun q => decide (q≤a.C.l ∨ a.C.r≤q))=true ∧
  (0.00000040:ℚ)<boundScore a.C (coefficients plane a.mid)
instance (plane : Plane) (a : Tagged) : Decidable (hits plane a) := by unfold hits; infer_instance
theorem valid_blocks : selectedPlanes.all (fun plane => blocks.all (fun a => decide (hits plane a)))=true := by native_decide
def adjacent (start : ℚ) : List Tagged→Bool
  | [] => decide (start=1)
  | a::l => decide (a.C.l=start) && adjacent a.C.r l
theorem adjacent_actual : adjacent 0 blocks=true := by decide +kernel
private theorem block_contains (l : List Tagged) (q : ℚ) (x : ℝ)
    (h : adjacent q l=true) (hql : (q:ℝ)≤x) (h1 : x<1) :
    ∃ a∈l, (a.C.l:ℝ)≤x ∧ x≤(a.C.r:ℝ) := by
  induction l generalizing q with
  | nil =>
    have hq : q=1 := of_decide_eq_true h
    rw [hq] at hql
    push_cast at hql
    linarith
  | cons a l ih =>
    have H : (decide (a.C.l=q) && adjacent a.C.r l)=true := h
    simp only [Bool.and_eq_true] at H
    obtain ⟨hA,hT⟩ := H
    have hA' : a.C.l=q := of_decide_eq_true hA
    by_cases hx : x≤(a.C.r:ℝ)
    · exact ⟨a,by simp,hA' ▸ hql,hx⟩
    · obtain ⟨b,hb,hl,hr⟩ := ih a.C.r hT (le_of_not_ge hx) 
      exact ⟨b,List.mem_cons_of_mem _ hb,hl,hr⟩
private theorem prod_lb (a l r : ℚ) (x : ℝ) (hl : (l:ℝ)≤x) (hr : x≤(r:ℝ)) :
    (productLower a l r:ℝ)≤(a:ℝ)*x := by
  unfold productLower
  split
  · rename_i H
    rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr H)
  · rename_i H
    rw [Rat.cast_mul]
    exact mul_le_mul_of_nonpos_left hr (Rat.cast_nonpos.mpr (le_of_lt (lt_of_not_ge H)))
theorem bound_real (C : Cell) (c : Coeff) (hv : C.Valid) (x : ℝ) (hl : (C.l:ℝ)≤x) (hr : x≤(C.r:ℝ)) :
    (boundScore C c:ℝ)≤actualScore c x := by
  obtain ⟨⟨A,B⟩,⟨C1,D⟩,⟨E,F⟩,⟨G,H⟩⟩ := actual_cell_enclosure C hv x hl hr
  unfold boundScore actualScore
  push_cast
  linarith only [prod_lb c.lx _ _ _ hl hr,prod_lb c.e _ _ _ A B,
    prod_lb c.f _ _ _ C1 D,prod_lb c.g _ _ _ E F,prod_lb c.z _ _ _ G H]
theorem selected_plane_real_band (plane : Plane) (hplane : plane∈selectedPlanes) (x : ℝ) (h0 : 0≤x) (h1 : x<1) :
    ∃ a∈blocks, (a.C.l:ℝ)≤x ∧ x≤(a.C.r:ℝ) ∧
      0.00000040 < actualScore (coefficients plane a.mid) x ∧
      (∀ q ∈ rowCuts plane, x≠(q:ℝ) →
        (((q:ℝ)<x ↔ q<a.mid) ∧ ((q:ℝ)≤x ↔ q≤a.mid))) := by
  obtain ⟨a,ha,hl,hr⟩ := block_contains blocks 0 x adjacent_actual (by exact_mod_cast h0) h1
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp valid_blocks plane hplane) a ha)
  obtain ⟨hV,hM,hM',hC,hS⟩ := H
  have HB := bound_real a.C (coefficients plane a.mid) hV x hl hr
  have Z : ((0.00000040:ℚ):ℝ) < (boundScore a.C (coefficients plane a.mid):ℝ) := Rat.cast_lt.mpr hS
  push_cast at Z
  refine ⟨a,ha,hl,hr,Z.trans_le HB,?_⟩
  intro q hq hx
  have hh : q≤a.C.l ∨ a.C.r≤q := of_decide_eq_true (List.all_eq_true.mp hC q hq)
  rcases hh with hh|hh
  · have hql : (q:ℝ)≤(a.C.l:ℝ) := Rat.cast_le.mpr hh
    have hq' : (q:ℝ)<x := lt_of_le_of_ne (hql.trans hl) (Ne.symm hx)
    have hqM : q<a.mid := hh.trans_lt hM
    simp [hq',hq'.le,hqM,hqM.le]
  · have hqr : (a.C.r:ℝ)≤(q:ℝ) := Rat.cast_le.mpr hh
    have hq' : x<(q:ℝ) := lt_of_le_of_ne (hr.trans hqr) hx
    have hqM : a.mid<q := hM'.trans_le hh
    simp [not_lt_of_ge hq'.le,not_le_of_gt hq',not_lt_of_ge hqM.le,not_le_of_gt hqM]
end FranklV22YZSecondTierWholeRows
#print axioms FranklV22YZSecondTierWholeRows.selected_plane_real_band
