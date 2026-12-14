import Suite.PPTV24QuantRealForwardRationalization
import Suite.PPTV24QuantGrowthDimensionInversion

namespace LeanSuite.PPTSlot
open Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
local notation "J" => PPTChoi.choi

def QuantRationalChannelIndex (K : Type) [Fintype K] [DecidableEq K] (m : ℕ) : Prop :=
  ∃ G : Matrix K K ℂ→ₗ[ℂ]Matrix K K ℂ,
    G 1=1 ∧ (∀ Z,(G Z).trace=Z.trace) ∧ (J G).PosSemidef ∧
    ptWord (J G)=J G ∧ ptLabel (J G)=J G ∧ EntryRat (J G) ∧
    ¬productSeparable (J (iterPositive G m)) ∧ productSeparable (J (iterPositive G (m+1)))

theorem quant_channel_preserve_exact_index_by_padding (K : Type) [Fintype K] [DecidableEq K]
    (m d : ℕ) (H : QuantRationalChannelIndex K m) (h : Fintype.card K≤d) :
    ∃ L : Type, ∃ f : Fintype L, ∃ e : DecidableEq L,
      @Fintype.card L f=d ∧ @QuantRationalChannelIndex L f e m := by
  let r := d-Fintype.card K
  by_cases E : r=0
  · exact ⟨K,inferInstance,inferInstance,by dsimp [r] at E; omega,H⟩
  · have r0 : 0<r := Nat.pos_of_ne_zero E
    let L := Σ i,padTypes K r i
    obtain ⟨G,U,T,P,W,B,R,No,Yes⟩:=H
    let G' := assembledBlockLinearMap (padTypes K r) (padMaps G r)
    obtain ⟨U',T'⟩:=padMaps_unital_tp G r r0 U T
    obtain ⟨P',W',B',R'⟩:=padded_choi_rational_ppt G ⟨P,W,B,R⟩ r
    have C := padded_power_noise_corner G r m r0 (1:ℂ) T U
    simp only [one_smul,sub_self,zero_smul,add_zero,one_pow,zero_mul] at C
    have N : ¬productSeparable (J (iterPositive G' m)) := by
      intro Gs
      have S := any_choi_separable_compression (padTypes K r) _ Gs false false
      rw [C] at S
      exact No S
    refine ⟨L,inferInstance,inferInstance,?_,G',U',T',P',W',B',R',N,
      padMaps_power_EB G r (m+1) r0 Yes⟩
    exact (padded_card (K:=K) r).trans (Nat.add_sub_of_le h)

/-- Genuine real forward data, without losing the list of actual
stage dimensions behind an existential factorization. -/
structure QuantGrowingForwardData (m : ℕ) where
  H : Fin (m+2)→Type
  [f : ∀ i,Fintype (H i)]
  [e : ∀ i,DecidableEq (H i)]
  nonempty : ∀ i,0<Fintype.card (H i)
  size : ∀ i,Fintype.card (H i)≤quantGrowthBase^((1+7*m)*256^m:ℕ)
  data : ForwardChoi H
  ppt : ∀ i j,RealPPTLink (data i j)
  zero : ∀ i j : Fin (m+2),j.val≠i.val+1→data i j=0
  nonzero : ∀ i j : Fin (m+2),j.val=i.val+1→data i j≠0
  sep : ¬productSeparable
    (J (dependentBlockPow H (fun i j=>mapFromChoi (data i j)) m 0 (Fin.last (m+1))))

attribute [instance] QuantGrowingForwardData.f QuantGrowingForwardData.e

/-- Dimension-controlled rational, bistochastic final channels in
every sufficiently large dimension. The remaining input is the
actual nonseparable real forward chain from the growing seed. -/
theorem quant_loglog_channel_from_actual_growing_forward
    (h : ∀ m : ℕ,0<m→Nonempty (QuantGrowingForwardData m)) :
    ∀ᶠ d : ℕ in atTop, ∃ m : ℕ, Real.log (Real.log (d:ℝ))/36≤(m:ℝ) ∧
      ∃ K : Type, ∃ f : Fintype K, ∃ e : DecidableEq K,
        @Fintype.card K f=d ∧ @QuantRationalChannelIndex K f e m := by
  filter_upwards [quant_growth_tower_fit_all_large_dimensions] with d hd
  obtain ⟨m,m0,B,hm⟩:=hd
  obtain ⟨Q⟩:=h m m0
  have sz := quant_growth_directed_card_budget m Q.H Q.size
  have C : QuantRationalChannelIndex (Σ i,Q.H i) m :=
    quant_directed_channel_from_fixed_real_forward Q.H Q.data Q.nonempty Q.ppt Q.zero Q.nonzero Q.sep
  exact ⟨m,hm,quant_channel_preserve_exact_index_by_padding _ m d C (sz.trans B)⟩

#print axioms quant_channel_preserve_exact_index_by_padding
#print axioms quant_loglog_channel_from_actual_growing_forward
end
end LeanSuite.PPTSlot
