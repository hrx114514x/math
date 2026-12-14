import Suite.PrattResumeIteratesSeedFirstMomentTelescope
import Suite.PrattResumeIteratesSeedCompanionFullRow

namespace Pratt
open Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem pratt_seed_weighted_progression_interval (q a n : ℕ) (w : ℕ→ℝ) :
    prattEarlyProgressionWeighted q a n w =
    ∑ p∈Finset.Ioc a (a+n), if p.Prime ∧ p%q=1 then w p else 0 := by
  induction n with
  | zero => simp [prattEarlyProgressionWeighted]
  | succ n ih =>
    have hI : Finset.Ioc a (a+(n+1))=insert (a+n+1) (Finset.Ioc a (a+n)) := by
      ext p
      simp only [Finset.mem_Ioc,Finset.mem_insert]
      omega
    unfold prattEarlyProgressionWeighted at *
    rw [Finset.sum_range_succ,ih,hI,Finset.sum_insert]
    · ring
    · simp

theorem pratt_seed_integer_cell_cuts (L Z : ℝ) (hL : 1<L) (hLZ : L≤Z) :
    let a := ⌈L⌉₊-1
    let B := ⌊Z⌋₊
    (a:ℝ)<L ∧ L≤(a:ℝ)+1 ∧ (B:ℝ)≤Z ∧ Z<(B:ℝ)+1 ∧ a≤B ∧
    ∀ p : ℕ, (a<p ∧ p≤B)↔(L≤(p:ℝ) ∧ (p:ℝ)≤Z) := by
  dsimp only
  have hc : 0<⌈L⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hsa : ⌈L⌉₊-1+1=⌈L⌉₊ := by omega
  have hA : ((⌈L⌉₊-1:ℕ):ℝ)<L := by
    rw [←Nat.lt_ceil]
    omega
  have hA' : L≤((⌈L⌉₊-1:ℕ):ℝ)+1 := by
    rw [←Nat.cast_succ]
    exact hsa ▸ Nat.le_ceil L
  have hZ0 : 0≤Z := by linarith
  have hB := Nat.floor_le hZ0
  have hB' := Nat.lt_floor_add_one Z
  have hAB : ⌈L⌉₊-1≤⌊Z⌋₊ := (Nat.le_floor_iff hZ0).mpr (hA.le.trans hLZ)
  refine ⟨hA,hA',hB,hB',hAB,?_⟩
  intro p
  rw [Nat.le_floor_iff hZ0]
  have H : ⌈L⌉₊-1<p ↔ ⌈L⌉₊≤p := by omega
  rw [H,Nat.ceil_le]

theorem pratt_seed_actual_lift_integer_cell (P q : ℕ) (θ Z : ℝ) (w : ℕ→ℝ)
    (hq : q.Prime) (hθ : 0<θ) (hL : 1<(q:ℝ)^(1/θ))
    (hZ : Z≤2*(P:ℝ)) (hLZ : (q:ℝ)^(1/θ)≤Z) :
    let a := ⌈(q:ℝ)^(1/θ)⌉₊-1
    let B := ⌊Z⌋₊
    prattFixedSpreadLift P θ (fun p=>if (p:ℝ)≤Z then w p else 0) q =
    prattEarlyProgressionWeighted q a (B-a) w := by
  dsimp only
  let L := (q:ℝ)^(1/θ)
  let a := ⌈L⌉₊-1
  let B := ⌊Z⌋₊
  obtain ⟨ha,ha',hB,hB',hAB,hCuts⟩ := pratt_seed_integer_cell_cuts L Z hL hLZ
  change _=prattEarlyProgressionWeighted q a (B-a) w
  rw [pratt_seed_weighted_progression_interval,show a+(B-a)=B by omega]
  unfold prattFixedSpreadLift
  let F := fun p : ℕ=>q∈(p-1).primeFactors ∧ (q:ℝ)≤(p:ℝ)^θ
  let T := fun p : ℕ=>p.Prime ∧ p%q=1
  let U := prattSpreadAllPrimes P
  have hLeft : (∑ p∈U, if F p then (if (p:ℝ)≤Z then w p else 0) else 0) =
      ∑ p∈U,if F p ∧ (p:ℝ)≤Z then w p else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hf : F p <;> by_cases hz : (p:ℝ)≤Z <;>
      simp only [hf,hz,true_and,false_and,if_true,if_false]
  change (∑ p∈U,if F p then (if (p:ℝ)≤Z then w p else 0) else 0)=
    ∑ p∈Finset.Ioc a B,if T p then w p else 0
  rw [hLeft,←Finset.sum_filter,←Finset.sum_filter]
  congr 1
  ext p
  have hpow : (q:ℝ)≤(p:ℝ)^θ ↔ L≤(p:ℝ) := by
    have hp0 : 0≤(p:ℝ) := by positivity
    have hq0 : 0≤(q:ℝ) := by positivity
    have hθ' : 0<1/θ := by positivity
    have hE₁ : ((p:ℝ)^θ)^(1/θ)=(p:ℝ) := by
      rw [←Real.rpow_mul hp0,show θ*(1/θ)=1 by field_simp [hθ.ne'],Real.rpow_one]
    have hE₂ : L^θ=(q:ℝ) := by
      dsimp [L]
      rw [←Real.rpow_mul hq0,show (1/θ)*θ=1 by field_simp [hθ.ne'],Real.rpow_one]
    exact ⟨fun h=>hE₁ ▸ Real.rpow_le_rpow hq0 h hθ'.le,
      fun h=>hE₂ ▸ Real.rpow_le_rpow (by dsimp [L]; positivity) h hθ.le⟩
  have hmod (hp : p.Prime) : q∈(p-1).primeFactors ↔ p%q=1 := by
    have hp0 : p-1≠0 := by have := hp.two_le; omega
    have I : q∈(p-1).primeFactors ↔ q∣p-1 :=
      ⟨fun h=>(Nat.mem_primeFactors.mp h).2.1,fun h=>Nat.mem_primeFactors.mpr ⟨hq,h,hp0⟩⟩
    rw [I]
    constructor
    · intro h
      obtain ⟨r,hr⟩ := h
      have he : p=q*r+1 := by have := hp.two_le; omega
      rw [he,Nat.add_mod]
      have hd1 : 1<q := hq.one_lt
      simp [Nat.mod_eq_of_lt hd1]
    · intro h
      have H := Nat.mod_add_div p q
      rw [h] at H
      exact ⟨p/q,by omega⟩
  simp only [U,prattSpreadAllPrimes,F,T,Finset.mem_Icc,Finset.mem_Ioc,Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨_,_⟩,hp⟩,⟨hpF,hS⟩,hpZ⟩
    exact ⟨(hCuts p).mpr ⟨hpow.mp hS,hpZ⟩,hp,(hmod hp).mp hpF⟩
  · rintro ⟨hpI,hp,hM⟩
    obtain ⟨hLp,hpZ⟩ := (hCuts p).mp hpI
    have hBound : p≤2*P := by exact_mod_cast hpZ.trans hZ
    exact ⟨⟨⟨hp.two_le,hBound⟩,hp⟩,⟨(hmod hp).mpr hM,hpow.mpr hLp⟩,hpZ⟩

#print axioms pratt_seed_actual_lift_integer_cell
end
end Pratt
