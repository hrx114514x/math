import Suite.RankV10ActualKoszulAffineToHomogeneousPatch
import Suite.RankV10ActualTotalKoszulCechChase
namespace PPTRank
open scoped BigOperators

/-- Multiplying any actual Laurent total grid by a common expression
commutes with both the local Koszul maps and Čech restrictions. -/
theorem actual_total_koszul_differential_commutes_with_global_multiplication
    {I J K R : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K] [CommRing R]
    (w : K→R) (c : Finset K→Finset I→Finset J→R) (ell : R)
    (k : Finset K) (s : Finset I) (t : Finset J) :
    segreCechKoszulTotalDifferential w (fun k s t => ell*c k s t) k s t=
      ell*segreCechKoszulTotalDifferential w c k s t := by
  unfold segreCechKoszulTotalDifferential segreKoszulHorizontal segreKoszulVertical
    productCechDifferential cechIncidenceDifferential weightedKoszulDifferential
  simp only [mul_add]
  have H₁ : (∑ i∈s,(-1:R)^(cechPrecedingCount s i)*(ell*c k (s.erase i) t)) =
      ∑ i∈s,ell*((-1:R)^(cechPrecedingCount s i)*c k (s.erase i) t) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  have H₂ : (∑ i∈t,(-1:R)^(cechPrecedingCount t i)*(ell*c k s (t.erase i))) =
      ∑ i∈t,ell*((-1:R)^(cechPrecedingCount t i)*c k s (t.erase i)) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  have H₃ : (∑ i∈k,(-1:R)^(cechPrecedingCount k i)*w i*(ell*c (k.erase i) s t)) =
      ∑ i∈k,ell*((-1:R)^(cechPrecedingCount k i)*w i*c (k.erase i) s t) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  rw [H₁,H₂,H₃]
  simp only [←Finset.mul_sum]
  ring

theorem actual_segre_laurent_grid_global_multiplication_valid
    {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K] [CommRing R]
    (τ n r : ℤ) (ell : SegreLaurentRing I J R)
    (hell : ∀ a∈ell.support,
      (∀ q,0≤a.1 q) ∧ (∀ q,0≤a.2 q) ∧ (∑ q,a.1 q)=r ∧ (∑ q,a.2 q)=0)
    (c : SegreLaurentTotalGrid I J K R) (hc : ValidSegreLaurentTotalGrid τ n c) :
    ValidSegreLaurentTotalGrid (r+τ) n (fun k s t => ell*c k s t) := by
  constructor
  · intro k s t
    have H := segre_laurent_cell_mul_nonnegative (hc.cell k s t) hell
    simpa only [add_assoc,zero_add] using H
  · intro k s t h
    simp [hc.grade k s t h]

/-- One actual homogeneous horizontal filtration step, driven solely
by primitive data on dehomogenized affine coordinate charts.  The
source normal rank / normal ideal arguments supply these local
primitives, and the result carries a true total boundary in twist τ+r. -/
theorem actual_segre_valid_total_cech_advances_from_affine_patch_primitives
    {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K]
    [LinearOrder I] [LinearOrder J] [LinearOrder K] [CommRing R]
    (w : K→SegreLaurentRing I J R)
    (hw : ∀ k,∀ a∈(w k).support,
      (∀ q,0≤a.1 q) ∧ (∀ q,0≤a.2 q) ∧ (∑ q,a.1 q)=1 ∧ (∑ q,a.2 q)=1)
    (ell : SegreLaurentRing I J R) (τ r : ℤ)
    (hell : ∀ a∈ell.support,
      (∀ q,0≤a.1 q) ∧ (∀ q,0≤a.2 q) ∧ (∑ q,a.1 q)=r ∧ (∑ q,a.2 q)=0)
    (p : ℕ) (hp : p ≤ Fintype.card K+2)
    (c : SegreLaurentTotalGrid I J K R) (hc : ValidSegreLaurentTotalGrid τ 0 c)
    (hBelow : vanishesBelowTotalCechCard p c)
    (hPatch : ∀ s : Finset I,∀ t : Finset J,
      s.card+t.card=p→∀ i∈s,∀ j∈t,
      ∃ a : Finset K→SegreLaurentRing I J R,
        (∀ k,segreAffineLaurentCoefficients s t i j (a k)) ∧
        (∀ k,k.card+1≠Fintype.card K+2-p→a k=0) ∧
        ∀ k,weightedKoszulDifferential (fun z => segreLaurentDehomogenize i j (w z)) a k=
          segreLaurentDehomogenize i j (ell*c k s t)) :
    ∃ b : SegreLaurentTotalGrid I J K R,
      ValidSegreLaurentTotalGrid (r+τ) (-1) b ∧
      ValidSegreLaurentTotalGrid (r+τ) 0
        (fun k s t => ell*c k s t-segreCechKoszulTotalDifferential w b k s t) ∧
      vanishesBelowTotalCechCard (p+1)
        (fun k s t => ell*c k s t-segreCechKoszulTotalDifferential w b k s t) := by
  classical
  let d := Fintype.card K
  let q := d+2-p
  have hq : q+p=d+2 := by dsimp [q,d]; omega
  have hqZ : (q:ℤ)+p=d+2 := by exact_mod_cast hq
  have hcDeg (s : Finset I) (t : Finset J) (hst : s.card+t.card=p)
      (k : Finset K) (hk : k.card≠q) : c k s t=0 := by
    apply hc.grade
    exact fun H => hk (by omega)
  have prim (s : Finset I) (t : Finset J) (hst : s.card+t.card=p) :
      ∃ a : Finset K→SegreLaurentRing I J R,
        (∀ k,segreLaurentCell s t (r+(τ+((q:ℤ)-d))-1) ((q:ℤ)-d-1) (a k)) ∧
        (∀ k,k.card+1≠q→a k=0) ∧
        ∀ k,weightedKoszulDifferential w a k=ell*c k s t := by
    by_cases hs : s.Nonempty
    · by_cases ht : t.Nonempty
      · obtain ⟨i,hi⟩ := hs
        obtain ⟨j,hj⟩ := ht
        obtain ⟨b,hb₁,hb₂,hb₃⟩ := hPatch s t hst i hi j hj
        have hCells (k : Finset K) : segreLaurentCell s t (τ+((q:ℤ)-d)) ((q:ℤ)-d) (c k s t) := by
          by_cases hk : k.card=q
          · simpa [hk,d] using hc.cell k s t
          · rw [hcDeg s t hst k hk]
            exact segre_laurent_cell_zero _ _ _ _
        exact actual_koszul_affine_to_homogeneous_patch_primitive s t i j hi hj w hw ell r hell q
          (τ+((q:ℤ)-d)) ((q:ℤ)-d) (fun k => c k s t) hCells (hcDeg s t hst) b hb₁ hb₂ hb₃
      · have hC (k : Finset K) : c k s t=0 := by
          apply Finsupp.ext
          intro a
          apply Finsupp.not_mem_support_iff.mp
          intro h
          exact ht (hc.cell k s t a h).1.2.2.2
        exact ⟨0,(fun _ => segre_laurent_cell_zero _ _ _ _),(fun _ _ => rfl),
          (fun k => by simp [weightedKoszulDifferential,hC])⟩
    · have hC (k : Finset K) : c k s t=0 := by
        apply Finsupp.ext
        intro a
        apply Finsupp.not_mem_support_iff.mp
        intro h
        exact hs (hc.cell k s t a h).1.2.2.1
      exact ⟨0,(fun _ => segre_laurent_cell_zero _ _ _ _),(fun _ _ => rfl),
        (fun k => by simp [weightedKoszulDifferential,hC])⟩
  let sg (s : Finset I) (t : Finset J) : SegreLaurentRing I J R := (-1)^(s.card+t.card)
  let b (k : Finset K) (s : Finset I) (t : Finset J) :=
    if H : s.card+t.card=p then sg s t*Classical.choose (prim s t H) k else 0
  have hb (k : Finset K) (s : Finset I) (t : Finset J) (h : s.card+t.card≠p) : b k s t=0 := by simp [b,h]
  have hBv : ValidSegreLaurentTotalGrid (r+τ) (-1) b := by
    constructor
    · intro k s t
      by_cases H : s.card+t.card=p
      · have bEq : b k s t=sg s t*Classical.choose (prim s t H) k := dif_pos H
        rw [bEq]
        have hP := Classical.choose_spec (prim s t H)
        by_cases hK : k.card+1=q
        · have Hz : ((k.card:ℤ)+1)=q := by exact_mod_cast hK
          have A : r+(τ+((q:ℤ)-d))-1=(r+τ)+((k.card:ℤ)-Fintype.card K) := by dsimp [d]; omega
          have B : (q:ℤ)-d-1=(k.card:ℤ)-Fintype.card K := by dsimp [d]; omega
          exact (A ▸ B ▸ segre_laurent_cell_signed (hP.1 k) _)
        · rw [hP.2.1 k hK,mul_zero]
          exact segre_laurent_cell_zero _ _ _ _
      · rw [hb k s t H]
        exact segre_laurent_cell_zero _ _ _ _
    · intro k s t H
      by_cases h : s.card+t.card=p
      · have hK : k.card+1≠q := by
          intro hx
          exact H (by omega)
        have bEq : b k s t=sg s t*Classical.choose (prim s t h) k := dif_pos h
        rw [bEq,(Classical.choose_spec (prim s t h)).2.1 k hK,mul_zero]
      · exact hb k s t h
  refine ⟨b,hBv,?_,?_⟩
  · have hD := valid_segre_laurent_total_differential hBv w hw
    have hz : (-1:ℤ)+1=0 := by norm_num
    rw [hz] at hD
    exact valid_segre_laurent_total_grid_sub
      (actual_segre_laurent_grid_global_multiplication_valid τ 0 r ell hell c hc) hD
  · intro k s t h
    have hBbelow : vanishesBelowTotalCechCard p b := fun k s t hl => hb k s t (ne_of_lt hl)
    change ell*c k s t-(segreKoszulVertical b k s t+sg s t*segreKoszulHorizontal w b k s t)=0
    rw [segre_koszul_vertical_vanishes_on_or_below_first_cech_card b p hBbelow k s t (by omega),zero_add]
    by_cases hk : s.card+t.card=p
    · have H (u : Finset K) : b u s t=sg s t*Classical.choose (prim s t hk) u := dif_pos hk
      unfold segreKoszulHorizontal
      simp_rw [H]
      rw [weighted_koszul_differential_globally_scales,(Classical.choose_spec (prim s t hk)).2.2 k]
      have Hsg : sg s t*sg s t=1 := by dsimp [sg]; rw [←mul_pow]; simp
      rw [←mul_assoc,Hsg,one_mul,sub_self]
    · have hl : s.card+t.card<p := by omega
      rw [hBelow k s t hl,mul_zero]
      simp [segreKoszulHorizontal,weightedKoszulDifferential,hb _ s t hk]

#print axioms actual_segre_valid_total_cech_advances_from_affine_patch_primitives
end PPTRank
