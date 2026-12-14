import Suite.PrattResumeIteratesSeedBaseOneAlpha
import Suite.PrattResumeIteratesSeedBaseUniformGrow
import Suite.PrattResumeIteratesSeedBaseMesh

namespace Pratt
open Filter Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Actual bounded-depth base range of iterates §2. Holds down to
exp(α L^η) for each fixed α>0, allowing all recursive child dyads,
and uniformly in the legitimate modulus, stripe and ordinal. -/
theorem pratt_seed_bounded_depth_base (hBV : PrattIteratesDyadicBV) (η δ : ℝ)
    (hη : 0<η) (hδ : 0≤δ) (k : ℕ) :
    ∀ α : ℝ,0<α → ∃ c : ℝ,0<c ∧ ∀ᶠ M : ℕ in atTop,
      ∀ (X : ℕ) (T : ℝ) (e : PrattIteratesSeedChoice),
      2*M≤X → 0≤T → α*Real.exp (η*T)≤Real.log (M:ℝ) →
      2≤e.modulus → 0<e.stripes → e.stripe<e.stripes →
      ((e.modulus*e.stripes:ℕ):ℝ)≤Real.exp (δ*T) →
      c*Real.exp (-δ*T)*(M:ℝ)/Real.log (M:ℝ)≤
        (((prattSeedPrimeDyad M).filter (fun p=>PrattIteratesSeedAt X e (k+1) p)).card:ℝ) := by
  induction k with
  | zero =>
    intro α hα
    obtain ⟨c,hc,N₀,hBase⟩ := pratt_seed_base_one_source_uniform_scale η δ α hη hδ hα hBV
    refine ⟨c,hc,?_⟩
    filter_upwards [eventually_ge_atTop N₀] with M hM
    intro X T e hX hT hAbs hD hS hIdx hDS
    exact hBase M hM X hX T hT hAbs e hD hS hIdx hDS
  | succ k ih =>
    intro α hα
    obtain ⟨c,hc,hPrev⟩ := ih (α/10) (by positivity)
    let L := Real.log 2
    have hL : 0<L := Real.log_pos (by norm_num)
    let C := c/(20*L)
    have hC : 0<C := by dsimp [C]; positivity
    obtain ⟨c',hc',hGrow⟩ := pratt_seed_base_growth_uniform_from_mass η δ α C hη hδ hα hC hBV
    obtain ⟨Q,hQ⟩ := eventually_atTop.mp hPrev
    let Q' := max Q 2
    have hCast : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hChild := ((tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).comp hCast).eventually_ge_atTop (Q':ℝ)
    refine ⟨c',hc',?_⟩
    filter_upwards [hGrow,pratt_seed_base_child_dyad_mesh,hChild,eventually_ge_atTop (2:ℕ)]
      with M hG hMesh hCh hM
    intro X T e hX hT hScale hD hS hIdx hDS
    obtain ⟨a,n,hn,hLo,hUp⟩ := hMesh
    change (Q':ℝ)≤(M:ℝ)^(1/10:ℝ) at hCh
    let V := Real.log (M:ℝ)
    let A := (Finset.Icc 2 M).filter (fun q : ℕ=>q.Prime ∧ (M:ℝ)^(1/10:ℝ)≤(q:ℝ) ∧
      (q:ℝ)≤(M:ℝ)^(1/5:ℝ) ∧ PrattIteratesSeedAt X e (k+1) q)
    have hM1 : (1:ℝ)<M := by exact_mod_cast (show 1<M by omega)
    have hM0 := zero_lt_one.trans hM1
    have hV : 0<V := Real.log_pos hM1
    have hMhi : (M:ℝ)^(1/5:ℝ)≤(M:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM1.le
        (show (1/5:ℝ)≤1 by norm_num)
    have hOne (i : ℕ) (hi : i∈Finset.range n) :
        c*Real.exp (-δ*T)*((2^((a+i)+1):ℕ):ℝ)/V≤
          (((A.filter (fun q=>2^(a+i)<q ∧ q≤2^((a+i)+1))).card):ℝ) := by
      let N := (2^(a+i):ℕ)
      have hN' : 2^(a+i+1)=2*N := by rw [pow_succ,mul_comm]
      have hi' := Finset.mem_range.mp hi
      have hNlo : (M:ℝ)^(1/10:ℝ)≤(N:ℝ) := hLo.trans (by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show a≤a+i by omega)))
      have hNhi : 2*(N:ℝ)≤(M:ℝ)^(1/5:ℝ) := by
        have H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show a+i+1≤a+n by omega)
        rw [hN'] at H
        exact (show (2:ℝ)*(N:ℝ)≤((2^(a+n):ℕ):ℝ) by exact_mod_cast H).trans hUp
      have hQN : Q'≤N := by exact_mod_cast hCh.trans hNlo
      have hN2 : 2≤N := (le_max_right _ _).trans hQN
      have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
      have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
      have hVN := Real.log_pos hN1
      have hN0' : (N:ℝ)≤2*(N:ℝ) := by linarith
      have hNX : 2*N≤X := by
        have H : 2*N≤M := by exact_mod_cast hNhi.trans hMhi
        omega
      have hNscale : (α/10)*Real.exp (η*T)≤Real.log (N:ℝ) := by
        have H := Real.log_le_log (Real.rpow_pos_of_pos hM0 _) hNlo
        rw [Real.log_rpow hM0] at H
        change α*Real.exp (η*T)≤V at hScale
        linarith only [H,hScale]
      have hNV : 2*Real.log (N:ℝ)≤V := by
        have H := Real.log_le_log hN0 (hN0'.trans hNhi)
        rw [Real.log_rpow hM0] at H
        linarith only [H,hV.le]
      have hCount := hQ N ((le_max_left _ _).trans hQN) X T e hNX hT hNscale hD hS hIdx hDS
      apply le_trans _ (hCount.trans (Nat.cast_le.mpr (Finset.card_le_card ?_)))
      · rw [hN']; push_cast
        let z := c*Real.exp (-δ*T)*(N:ℝ)
        change _ ≤ z/Real.log (N:ℝ)
        calc
          _ = z/(V/2) := by dsimp only [z]; ring
          _ ≤ _ := div_le_div_of_nonneg_left (by dsimp [z]; positivity) hVN (by linarith)
      · intro q hq
        obtain ⟨hq,hs⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq,hqP⟩ := Finset.mem_filter.mp hq
        obtain ⟨hql,hqh⟩ := Finset.mem_Ioc.mp hq
        have hqlo : (N:ℝ)≤q := by exact_mod_cast hql.le
        have hqhi : (q:ℝ)≤2*(N:ℝ) := by exact_mod_cast hqh
        have hqM : q≤M := by exact_mod_cast hqhi.trans (hNhi.trans hMhi)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.two_le,hqM⟩,hqP,
            hNlo.trans hqlo,hqhi.trans hNhi,hs⟩,hql,by rw [hN']; exact hqh⟩
    have hMass := pratt_seed_base_child_mass M a n (c*Real.exp (-δ*T)) A (by omega)
      (by positivity) hn hUp hOne
    have hMass' : C*Real.exp (-δ*T)≤∑ q∈A,1/(q:ℝ) := (le_of_eq (by dsimp only [C,L]; ring)).trans hMass
    apply hG X (k+2) e T A (by omega) hScale _ hMass'
    intro q hq
    obtain ⟨_,hqP,hqLo,hqHi,hAt⟩ := Finset.mem_filter.mp hq
    have hPow : M≤q^10 := by
      have H := pow_le_pow_left₀ (Real.rpow_nonneg hM0.le _) hqLo 10
      rw [←Real.rpow_natCast,←Real.rpow_mul hM0.le,show (1/10:ℝ)*(10:ℕ)=1 by norm_num,Real.rpow_one] at H
      exact_mod_cast H
    exact ⟨hqP,hPow,hqHi,by simpa only [Nat.add_sub_cancel] using hAt⟩

#print axioms pratt_seed_bounded_depth_base
end
end Pratt
