import Suite.FranklV22ShiftSortedSupport
import Suite.FranklV22ShiftTableScore

namespace FranklV22ShiftMeshMinimum
set_option maxHeartbeats 5000000
open Finset FranklV22ShiftMeshOptimize FranklV22ShiftMeshCell FranklV22ShiftSortedSupport
open FranklV22ShiftVertexScore FranklV22ShiftMeshReplay FranklV22ShiftMeshTables FranklV10ShiftMesh
open FranklV22ShiftTwoAtomLift FranklV22ShiftTableScore FranklV22ShiftVertexWeights FranklV22ShiftMeshReplaySound

theorem grid_strict : grid.all (fun i => grid.all (fun j => decide (i<j → mesh i<mesh j)))=true := by native_decide

theorem z_strict {i j : J} (hij : i<j) : z i<z j := by
  have h₁ := List.all_eq_true.mp grid_strict i.val (List.mem_range.mpr i.isLt)
  have hh := of_decide_eq_true (List.all_eq_true.mp h₁ j.val (List.mem_range.mpr j.isLt))
  exact Rat.cast_lt.mpr (hh hij)

theorem z_ne_m (i : J) : z i≠m := by
  have hh := of_decide_eq_true (List.all_eq_true.mp no_node_equal i.val (List.mem_range.mpr i.isLt))
  intro he
  exact hh (Rat.cast_injective he)

theorem mean_bracket {p : J→ℝ} {i j : J} (hp : p∈P) (hij : i<j)
    (hi : 0<p i) (hj : 0<p j) (hs : ∀ k,0<p k→(i≤k ∧ k≤j)) :
    z i<m ∧ m<z j := by
  have hmm₁ : (∑ k,p k*(z k-z i))=m-z i := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hp.1.2.1,hp.1.2.2,one_mul]
  have hmm₂ : (∑ k,p k*(z j-z k))=z j-m := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hp.1.2.1,hp.1.2.2,one_mul]
  have hmono (x y : J) (hxy : x≤y) : z x≤z y := by
    rcases eq_or_lt_of_le hxy with rfl | hh
    · exact le_rfl
    · exact (z_strict hh).le
  have h₁ : 0<∑ k,p k*(z k-z i) := by
    apply sum_pos'
    · intro k _
      by_cases h : 0<p k
      · exact mul_nonneg h.le (sub_nonneg.mpr (hmono _ _ (hs k h).1))
      · rw [le_antisymm (le_of_not_gt h) (hp.1.1 k),zero_mul]
    · exact ⟨j,mem_univ _,mul_pos hj (sub_pos.mpr (z_strict hij))⟩
  have h₂ : 0<∑ k,p k*(z j-z k) := by
    apply sum_pos'
    · intro k _
      by_cases h : 0<p k
      · exact mul_nonneg h.le (sub_nonneg.mpr (hmono _ _ (hs k h).2))
      · rw [le_antisymm (le_of_not_gt h) (hp.1.1 k),zero_mul]
    · exact ⟨i,mem_univ _,mul_pos hi (sub_pos.mpr (z_strict hij))⟩
  rw [hmm₁] at h₁
  rw [hmm₂] at h₂
  exact ⟨sub_pos.mp h₁,sub_pos.mp h₂⟩

theorem bracket_checked {i j : J} (hij : i<j) (hi : z i<m) (hj : m<z j) :
    bracket i.val j.val=true := by
  unfold bracket
  exact decide_eq_true ⟨hij,Rat.cast_lt.mp hi,Rat.cast_lt.mp hj⟩

theorem support_gt_one {p : J→ℝ} (hp : p∈P) :
    1 < (univ.filter (fun i => 0<p i)).card := by
  let S := univ.filter (fun i => 0<p i)
  have hZ : ∀ i∉S,p i=0 := fun i hi => le_antisymm
    (le_of_not_gt (fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩))) (hp.1.1 i)
  by_contra hn
  obtain ⟨i,hi⟩ := card_le_one_iff_subset_singleton.mp (le_of_not_gt hn)
  have hz : ∀ k∉({i}:Finset J),p k=0 := fun k h => hZ k (fun hk => h (hi hk))
  have hM := restrict_weighted {i} p (fun _ => 1) hz
  have hZ' := restrict_weighted {i} p (fun k => z k) hz
  simp only [mul_one,sum_singleton,hp.1.2.1] at hM
  simp only [sum_singleton,hp.1.2.2,←hM,one_mul] at hZ'
  exact z_ne_m i hZ'.symm

theorem pair_bound {p : J→ℝ} (hp : p∈P) {i j : J} (hij : i<j)
    (hS : univ.filter (fun k => 0<p k)={i,j}) :
    (-0.0039:ℝ)<tableScore p := by
  have hz : ∀ k∉({i,j}:Finset J), p k=0 := by
    intro k hk
    refine le_antisymm (le_of_not_gt fun h => hk ?_) (hp.1.1 k)
    rw [←hS]; exact mem_filter.mpr ⟨mem_univ _,h⟩
  have hpos (k : J) (hk : k∈({i,j}:Finset J)) : 0<p k := by
    rw [←hS] at hk; exact (mem_filter.mp hk).2
  have hbr := mean_bracket hp hij (hpos i (by simp)) (hpos j (by simp))
    (fun k hk => by
      have hh : k∈({i,j}:Finset J) := hS ▸ mem_filter.mpr ⟨mem_univ _,hk⟩
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl
      · exact ⟨le_rfl,hij.le⟩
      · exact ⟨hij.le,le_rfl⟩)
  have hb := bracket_checked hij hbr.1 hbr.2
  have hM := restrict_weighted {i,j} p (fun _ => 1) hz
  have hZ := restrict_weighted {i,j} p (fun i => z i) hz
  have hE := restrict_weighted {i,j} p E hz
  simp only [sum_insert (not_mem_singleton.mpr hij.ne),sum_singleton,mul_one,hp.1.2.1] at hM
  simp only [sum_insert (not_mem_singleton.mpr hij.ne),sum_singleton,hp.1.2.2] at hZ
  simp only [sum_insert (not_mem_singleton.mpr hij.ne),sum_singleton] at hE
  have hs := pair_weights (z_strict hij) hM.symm hZ.symm
  have ha : p i=(pairA i.val j.val:ℝ) := by simpa [pairA,z,m,Rat.cast_div,Rat.cast_sub] using hs.1
  have hb' : p j=(pairB i.val j.val:ℝ) := by simpa [pairB,pairA,z,m,Rat.cast_div,Rat.cast_sub] using hs.2
  have hEnt : floorE≤outerEntropy i.val j.val := by
    have h' := hp.2
    rw [hE,ha,hb'] at h'
    have hh : (floorE:ℝ)≤(outerEntropy i.val j.val:ℝ) := by
      simpa only [E,η,outerEntropy,Rat.cast_add,Rat.cast_mul] using h'
    exact Rat.cast_le.mp hh
  rw [score_pair_cast p i j hij.ne _ _ ha hb' hz]
  have hh : ((-0.003596:ℚ):ℝ)<(score [(i.val,pairA i.val j.val),(j.val,pairB i.val j.val)]:ℝ) := Rat.cast_lt.mpr (pair_score i.isLt j.isLt hb hEnt)
  exact (show (-0.0039:ℝ)<((-0.003596:ℚ):ℝ) by norm_num).trans hh

theorem triple_bound {p : J→ℝ} (hp : p∈P) {i k j : J} (hik : i<k) (hkj : k<j)
    (hS : univ.filter (fun l => 0<p l)={i,k,j})
    (hT : (∑ l,p l*E l)=η) :
    (-0.0039:ℝ)<tableScore p := by
  have hij := hik.trans hkj
  have hz : ∀ l∉({i,k,j}:Finset J), p l=0 := by
    intro l hl
    refine le_antisymm (le_of_not_gt fun h => hl ?_) (hp.1.1 l)
    rw [←hS]; exact mem_filter.mpr ⟨mem_univ _,h⟩
  have hpos (l : J) (hl : l∈({i,k,j}:Finset J)) : 0<p l := by
    rw [←hS] at hl; exact (mem_filter.mp hl).2
  have hbr := mean_bracket hp hij (hpos i (by simp)) (hpos j (by simp))
    (fun l hl => by
      have hh : l∈({i,k,j}:Finset J) := hS ▸ mem_filter.mpr ⟨mem_univ _,hl⟩
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl|rfl
      · exact ⟨le_rfl,hij.le⟩
      · exact ⟨hik.le,hkj.le⟩
      · exact ⟨hij.le,le_rfl⟩)
  have hb := bracket_checked hij hbr.1 hbr.2
  have hM := restrict_weighted {i,k,j} p (fun _ => 1) hz
  have hZ := restrict_weighted {i,k,j} p (fun i => z i) hz
  have hE := restrict_weighted {i,k,j} p E hz
  have hni : i∉({k,j}:Finset J) := by simp [hik.ne,hij.ne]
  have hnk : k∉({j}:Finset J) := not_mem_singleton.mpr hkj.ne
  simp only [sum_insert hni,sum_insert hnk,sum_singleton,mul_one,hp.1.2.1] at hM
  simp only [sum_insert hni,sum_insert hnk,sum_singleton,hp.1.2.2] at hZ
  simp only [sum_insert hni,sum_insert hnk,sum_singleton,hT] at hE
  have hg := actual_three_node_gap i.isLt j.isLt k.isLt hb ⟨hik,hkj⟩
  change 0<triGap i.val j.val k.val at hg
  have hg' : (0:ℝ)<(triGap i.val j.val k.val:ℝ) := by exact_mod_cast hg
  have hgR : 0<E k-(z j-z k)/(z j-z i)*E i-(1-(z j-z k)/(z j-z i))*E j := by
    simpa [triGap,triP,triQ,z,E,Rat.cast_sub,Rat.cast_div,Rat.cast_mul] using hg'
  have hs := triple_weights (z_strict hij) (show p i+p k+p j=1 by linarith only [hM])
    (show p i*z i+p k*z k+p j*z j=m by linarith only [hZ])
    (show p i*E i+p k*E k+p j*E j=η by linarith only [hE]) hgR
  let w := triCenter i.val j.val k.val
  let A := pairA i.val j.val-triP i.val j.val k.val*w
  let B := pairB i.val j.val-triQ i.val j.val k.val*w
  have hca : p i=(A:ℝ) := by
    simpa only [A,w,triCenter,outerEntropy,triGap,triP,triQ,pairA,pairB,z,E,m,η,
      Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one] using hs.2.1
  have hcb : p k=(w:ℝ) := by
    simpa only [w,triCenter,outerEntropy,triGap,triP,triQ,pairA,pairB,z,E,m,η,
      Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one] using hs.1
  have hcc : p j=(B:ℝ) := by
    simpa only [B,w,triCenter,outerEntropy,triGap,triP,triQ,pairA,pairB,z,E,m,η,
      Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one] using hs.2.2
  have hw' : ((0:ℚ):ℝ)<(w:ℝ) := by
    simpa only [Rat.cast_zero,←hcb] using hpos k (by simp)
  have hw : 0<w := Rat.cast_lt.mp hw' 
  have hout : outerEntropy i.val j.val<floorE := by
    have hh : 0<(floorE-outerEntropy i.val j.val)/(triGap i.val j.val k.val) := hw
    have hh' := (lt_div_iff₀ hg).mp hh
    simp only [zero_mul] at hh'
    exact sub_pos.mp hh'
  have hA' : ((0:ℚ):ℝ)≤(A:ℝ) := by simpa only [Rat.cast_zero,←hca] using hp.1.1 i
  have hA : 0≤A := Rat.cast_le.mp hA' 
  have hB' : ((0:ℚ):ℝ)≤(B:ℝ) := by simpa only [Rat.cast_zero,←hcc] using hp.1.1 j
  have hB : 0≤B := Rat.cast_le.mp hB' 
  rw [score_triple_cast p i k j hik.ne hij.ne hkj.ne A w B hca hcb hcc hz]
  have h := triple_score i.isLt j.isLt k.isLt hb ⟨hik,hkj⟩ hout hA hB
  exact (show (-0.0039:ℝ)<((-0.003528:ℚ):ℝ) by norm_num).trans (Rat.cast_lt.mpr h)

theorem actual_mesh_lower {p : J→ℝ} (hp : p∈P) : (-0.0039:ℝ)<rawScore p := by
  obtain ⟨q,hq,hle,hcard,htight⟩ := mesh_minimizer hp
  have hmin := support_gt_one hq
  by_cases h2 : (univ.filter (fun l => 0<q l)).card=2
  · obtain ⟨i,j,hij,hS⟩ := sorted_pair h2
    exact (pair_bound hq hij hS).trans_le ((tableScore_le_raw hq).trans hle)
  · have h3 : (univ.filter (fun l => 0<q l)).card=3 := by omega
    obtain ⟨i,k,j,hik,hkj,hS⟩ := sorted_triple h3
    exact (triple_bound hq hik hkj hS (htight h3)).trans_le ((tableScore_le_raw hq).trans hle)

end FranklV22ShiftMeshMinimum
#print axioms FranklV22ShiftMeshMinimum.pair_bound

#print axioms FranklV22ShiftMeshMinimum.actual_mesh_lower
