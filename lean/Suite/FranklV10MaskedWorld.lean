import Suite.FranklV10MaskedFiniteZero
import Suite.FranklV10MaskedSite
import Suite.FranklV10MaskedSiteTower
import Mathlib.Data.Fintype.BigOperators

namespace FranklV10MaskedWorld
open Finset Set Real FranklV10MaskedConstants FranklV10MaskedConcreteChain FranklV10MaskedCoarsen
open FranklV10MaskedTraceProduct FranklV10MaskedSite FranklV10MaskedSiteTower FranklV10MaskedCoarsenTower
open FranklV10MaskedFiniteZero
noncomputable section
variable {U V : Type*}
local instance historyDecEq (k : ℕ) : DecidableEq (History k) := Classical.decEq _

structure Words (U : Type*) where
  support : Finset U
  mass : U→ℝ
  bit : U→ℕ→Bool
  nn : ∀ u∈support,0≤mass u
  prob : ∑ u∈support,mass u=1

abbrev Cell (n : ℕ) := Σ k : Fin n, History k × History k

def obs (Y : Words V) {n : ℕ} (j : Cell n) (v : V) : History j.1 :=
  zipHistory j.1 j.2.1 (trace Y.bit j.1 v)
def atomCell (Y : Words V) {n : ℕ} (j : Cell n) : Finset V :=
  Y.support.filter (fun v => obs Y j v=j.2.2)
def leftMass (X : Words U) {n : ℕ} (j : Cell n) :=
  fiberMass X.support X.mass (trace X.bit j.1) j.2.1
def cellMass (Y : Words V) {n : ℕ} (j : Cell n) :=
  ∑ v∈atomCell Y j,Y.mass v
def outer (X : Words U) (Y : Words V) {n : ℕ} (j : Cell n) :=
  leftMass X j*cellMass Y j
def xForecast (X : Words U) {n : ℕ} (j : Cell n) :=
  fiberMass (X.support.filter (fun u => X.bit u j.1=true)) X.mass (trace X.bit j.1) j.2.1 /
    leftMass X j
def qCell (Y : Words V) {n : ℕ} (j : Cell n) (v : V) :=
  Y.mass v*fullForecast Y.support Y.mass Y.bit j.1 v
def yForecast (Y : Words V) {n : ℕ} (j : Cell n) (v : V) := qCell Y j v/Y.mass v
def zForecast (Y : Words V) {n : ℕ} (j : Cell n) :=
  (∑ v∈atomCell Y j,qCell Y j v)/cellMass Y j
def w (Y : Words V) {n : ℕ} (j : Cell n) (v : V) := Y.mass v/cellMass Y j
def base (X : Words U) (Y : Words V) (n : ℕ) :=
  ∑ j : Cell n,outer X Y j*(∑ v∈atomCell Y j,w Y j v*bitEntropy (xForecast X j*yForecast Y j v))
def gain (X : Words U) (Y : Words V) (n : ℕ) :=
  ∑ j : Cell n,outer X Y j*xForecast X j*(bitEntropy (zForecast Y j)-
      (∑ v∈atomCell Y j,w Y j v*bitEntropy (yForecast Y j v)))
def tail (X : Words U) (Y : Words V) (n : ℕ) (b : ℝ) :=
  ∑ j : Cell n,outer X Y j*xForecast X j*(∑ v∈atomCell Y j,w Y j v*tailKL b (yForecast Y j v))
def softLoss (X : Words U) (Y : Words V) (n : ℕ) (a b : ℝ) :=
  ∑ j : Cell n,outer X Y j*xForecast X j*((log 2)*(b*max (a-xForecast X j) 0/(1-b*xForecast X j)))
def outEntropy (X : Words U) (Y : Words V) (n : ℕ) :=
  prefixEntropy (X.support×ˢY.support) (fun uv => X.mass uv.1*Y.mass uv.2)
    (fun uv k => X.bit uv.1 k && Y.bit uv.2 k) n

theorem atom_support (Y : Words V) {n : ℕ} (j : Cell n) {v : V} (h : v∈atomCell Y j) : v∈Y.support :=
  (mem_filter.mp h).1

theorem zForecast_actual (Y : Words V) {n : ℕ} (j : Cell n) :
    zForecast Y j = fiberMass (Y.support.filter (fun u => Y.bit u j.1=true)) Y.mass (obs Y j) j.2.2 /
      fiberMass Y.support Y.mass (obs Y j) j.2.2 := by
  have hh := (mask_actual_tower Y.support Y.mass Y.bit j.1 j.2.1 j.2.2 Y.nn).2
  change (∑ v∈atomCell Y j,qCell Y j v)=_ at hh
  unfold zForecast
  rw [hh]
  rfl

theorem actual_ledger_comparison (X : Words U) (Y : Words V) (n : ℕ) :
    (∑ j : Cell n,outer X Y j*bitEntropy (xForecast X j*zForecast Y j))≤outEntropy X Y n := by
  have hh := actual_masked_history_entropy X.support Y.support X.mass Y.mass X.bit Y.bit n
    X.nn Y.nn X.prob Y.prob
  dsimp only at hh
  unfold outEntropy
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range] at hh
  refine le_trans (le_of_eq ?_) hh
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro b _
  rw [zForecast_actual]
  rfl

/-- Distribution-free smooth masked-prefix correction, instantiated on
all actual concrete histories of two finite independent input laws.
The conditional forecast, each cell mass, and output entropy are all
computed from the true Boolean-word laws. -/
theorem actual_masked_entropy_smooth (X : Words U) (Y : Words V) (n : ℕ) {a b : ℝ}
    (ha : 0≤a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) :
    base X Y n + maskC a b*max (gain X Y n-tail X Y n b-softLoss X Y n a b) 0≤outEntropy X Y n := by
  classical
  have hP (j : Cell n) : 0≤outer X Y j :=
    mul_nonneg (mass_nonneg _ _ _ _ X.nn)
      (sum_nonneg (fun v hv => Y.nn v (atom_support Y j hv)))
  have hx (j : Cell n) : xForecast X j∈Icc (0:ℝ) 1 := by
    unfold xForecast leftMass
    exact FranklV10MaskedTower.posterior_unit (mass_nonneg _ _ _ _ X.nn)
      (mass_nonneg _ _ _ _ (fun u hu => X.nn u (mem_filter.mp hu).1))
      (mass_mono _ _ _ _ _ X.nn (filter_subset _ _))
  have hq (j : Cell n) (v : V) (hv : v∈atomCell Y j) :
      qCell Y j v∈Icc (0:ℝ) (Y.mass v) := by
    obtain ⟨h₀,h₁⟩ := fullForecast_unit Y.support Y.mass Y.bit j.1 v Y.nn
    have hp := Y.nn v (atom_support Y j hv)
    exact ⟨mul_nonneg hp h₀,mul_le_of_le_one_right hp h₁⟩
  have hc (j : Cell n) (hj : outer X Y j≠0) : 0<cellMass Y j := by
    have hn : 0≤cellMass Y j := sum_nonneg (fun v hv => Y.nn v (atom_support Y j hv))
    refine lt_of_le_of_ne hn ?_
    intro he
    apply hj
    simp [outer,← he]
  exact finite_entropy_smooth_zero univ (atomCell Y) (outer X Y) (xForecast X)
    (fun _ => Y.mass) (qCell Y) (fun j _ => hP j) ha ha' hb hb' (fun j _ => hx j)
    (fun j _ v hv => Y.nn v (atom_support Y j hv))
    (fun j _ v hv => (hq j v hv).1) (fun j _ v hv => (hq j v hv).2)
    (fun j _ hj => hc j hj) (actual_ledger_comparison X Y n)

end
end FranklV10MaskedWorld
#print axioms FranklV10MaskedWorld.actual_masked_entropy_smooth
