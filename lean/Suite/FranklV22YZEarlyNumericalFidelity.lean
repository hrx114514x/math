import Suite.FranklV22YZEarlyRawTransfer
import Suite.FranklV22YZEarlyDirectedFull

set_option maxHeartbeats 10000000
set_option maxRecDepth 5000

namespace FranklV22YZEarlyNumericalFidelity
open Real Set
open scoped BigOperators
open FranklV22YZEarlyRawTransfer
open FranklV22YZEarlyHingeContrast
open FranklV22YZEarlyCountSlope (poolH)
open FranklV22YZEarlyCountCurvature (mixedTangent mixedC)
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyTangent (A0)
open FranklV22ShiftEntropyConcave (h)
open FranklV22YZEarlyDirectedFull (officialData paid exactContrast)
open FranklV22YZIntervals (Holds)

private theorem be_eq_h (x : ℝ) : bitEntropy x=h x := by
  rw [bitEntropy_eq_bin,FranklV22ShiftLateScalar.h_eq_bin]

private theorem arityKL0 (a q : ℝ) :
    FranklV22YZEarlyCountCurvature.sourceKL a q 0 = -log (1-a*q) := by
  simp [FranklV22YZEarlyCountCurvature.sourceKL,FranklV22YZEarlyCountCurvature.KL,
    FranklV22YZEarlyCountCurvature.V]

private theorem arityKL1 (a q : ℝ) (ha : a∈Ioc (0:ℝ) (1/2)) (hq : q∈Ioo (0:ℝ) 1) :
    let v := a+q*(1-a)
    FranklV22YZEarlyCountCurvature.sourceKL a q 1 =
      a*log (a/v)+(1-a)*log ((1-a)/(1-v)) := by
  have b : 0<a+q*(1-a) :=
    add_pos_of_pos_of_nonneg ha.1 (mul_nonneg hq.1.le (by linarith [ha.2]))
  have c : a+q*(1-a)<1 := by nlinarith [mul_pos (sub_pos.mpr hq.2) (show 0<1-a by linarith [ha.2])]
  have E : FranklV22YZEarlyCountCurvature.V a q 1=a+q*(1-a) := by
    unfold FranklV22YZEarlyCountCurvature.V; ring
  dsimp
  unfold FranklV22YZEarlyCountCurvature.sourceKL FranklV22YZEarlyCountCurvature.KL
  rw [E,mul_one,log_div ha.1.ne' b.ne',log_div (show 1-a≠0 by linarith [ha.2])
    (sub_pos.mpr c).ne']

theorem officialFit_eq_literal (q m : ℝ) : (officialData q m).1=fitted q m := by
  let x0 := q
  let x1 := m
  let x2 := ((1:ℚ):ℝ)
  let x3 := ((2:ℚ):ℝ)
  let x4 := ((0.6112:ℚ):ℝ)
  let x5 := ((9.55:ℚ):ℝ)
  let x6 := ((0.2224:ℚ):ℝ)
  let x7 := ((0.03:ℚ):ℝ)
  let x8 := ((0.97:ℚ):ℝ)
  let x9 := ((0.25:ℚ):ℝ)
  let x10 := ((0.125:ℚ):ℝ)
  let x11 := Real.log x3
  let x12 := x4 * x4
  let x13 := x0 * x0
  let x14 := x1 * x1
  let x15 := h x4
  let x16 := h x1
  let x17 := h x0
  let x18 := h x12
  let x19 := h x13
  let x20 := ((0.5:ℚ):ℝ)
  let x21 := x20 - x12
  let x22 := x4 - x12
  let x23 := x21 / x22
  let x24 := ((0.014:ℚ):ℝ)
  let x25 := x23 - x24
  let x26 := h x9
  let x27 := h x10
  let x28 := x7 * x26
  let x29 := x8 * x27
  let x30 := x28 + x29
  let x31 := x30 / x11
  let x32 := x7 * x9
  let x33 := x8 * x10
  let x34 := x32 + x33
  let x35 := x2 + x6
  let x36 := x34 * x35
  let x37 := x36 / x6
  let x38 := x37 - x2
  let x41 := x1 / x0
  let x42 := x41 * x41
  let x43 := x41 * x17
  let x44 := x16 - x43
  let x45 := x42 * x19
  let x46 := x45 - x43
  let x47 := x18 - x15
  let x48 := x46 - x47
  let x49 := x0 + x0
  let x50 := x49 * x9
  let x51 := x0 * x0
  let x52 := x3 * x9
  let x53 := x2 - x52
  let x54 := x51 * x53
  let x55 := x50 + x54
  let x56 := h x55
  let x57 := x0 + x0
  let x58 := x57 * x10
  let x59 := x0 * x0
  let x60 := x3 * x10
  let x61 := x2 - x60
  let x62 := x59 * x61
  let x63 := x58 + x62
  let x64 := h x63
  let x65 := x7 * x56
  let x66 := x8 * x64
  let x67 := x65 + x66
  let x68 := x42 * x67
  let x69 := x3 * x41
  let x70 := x2 - x41
  let x71 := x69 * x70
  let x72 := x9 * x0
  let x73 := h x72
  let x74 := x10 * x0
  let x75 := h x74
  let x76 := x7 * x73
  let x77 := x8 * x75
  let x78 := x76 + x77
  let x79 := x71 * x78
  let x80 := x68 + x79
  let x81 := x3 * x31
  let x82 := x81 - x2
  let x83 := x44 * x82
  let x84 := x4 + x4
  let x85 := x84 * x9
  let x86 := x4 * x4
  let x87 := x3 * x9
  let x88 := x2 - x87
  let x89 := x86 * x88
  let x90 := x85 + x89
  let x91 := h x90
  let x92 := x4 + x4
  let x93 := x92 * x10
  let x94 := x4 * x4
  let x95 := x3 * x10
  let x96 := x2 - x95
  let x97 := x94 * x96
  let x98 := x93 + x97
  let x99 := h x98
  let x100 := x7 * x91
  let x101 := x8 * x99
  let x102 := x100 + x101
  let x103 := x102 - x15
  let x104 := x83 + x103
  let x105 := x104 + x16
  let x106 := x48 * x38
  let x107 := x105 - x106
  let x108 := h x14
  let x109 := x108 - x45
  let x110 := x109 * x31
  let x111 := x80 + x110
  let x112 := x107 - x111
  let x113 := h x14
  let x114 := x25 * x1
  let x115 := x2 - x25
  let x116 := x115 * x14
  let x117 := x114 + x116
  let x118 := h x117
  let x119 := x25 * x16
  let x120 := x118 - x119
  let x121 := x2 - x25
  let x122 := x121 * x113
  let x123 := x120 - x122
  let x124 := x25 * x4
  let x125 := x2 - x25
  let x126 := x125 * x12
  let x127 := x124 + x126
  let x128 := h x127
  let x129 := x25 * x15
  let x130 := x128 - x129
  let x131 := x2 - x25
  let x132 := x131 * x18
  let x133 := x130 - x132
  let x134 := x123 - x133
  let x135 := x6 * x134
  let x136 := x48 + x135
  let x137 := x5 * x136
  let x138 := x137 - x112
  let x139 := ((0.01746:ℚ):ℝ)
  let x140 := x44 * x139
  let x141 := x138 + x140
  let x142 := x2 - x41
  let x143 := ((0.045:ℚ):ℝ)
  let x144 := x142 * x143
  let x145 := x141 + x144
  let x146 := ((0.000072:ℚ):ℝ)
  let x147 := x145 + x146
  change x147 = fitted q m
  simp only [fitted,common,histPrice,sourceA,sourceν,sourceΓ,sourceS,sourceT,rank,referenceDiff,
    sourceθ,poolH,FranklV22YZEarlyCountSlope.kernel,be_eq_h,← FranklV22ShiftLateScalar.h_eq_bin,pow_two,mul_zero,zero_mul,
    zero_add,add_zero]
  dsimp only [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29,x30,x31,x32,x33,x34,x35,x36,x37,x38,x41,x42,x43,x44,x45,x46,x47,x48,x49,x50,x51,x52,x53,x54,x55,x56,x57,x58,x59,x60,x61,x62,x63,x64,x65,x66,x67,x68,x69,x70,x71,x72,x73,x74,x75,x76,x77,x78,x79,x80,x81,x82,x83,x84,x85,x86,x87,x88,x89,x90,x91,x92,x93,x94,x95,x96,x97,x98,x99,x100,x101,x102,x103,x104,x105,x106,x107,x108,x109,x110,x111,x112,x113,x114,x115,x116,x117,x118,x119,x120,x121,x122,x123,x124,x125,x126,x127,x128,x129,x130,x131,x132,x133,x134,x135,x136,x137,x138,x139,x140,x141,x142,x143,x144,x145,x146,x147]
  norm_num only [Rat.cast_ofNat,Rat.cast_ofScientific]
  ring_nf

theorem officialTransfer_eq_literal (q m : ℝ) (hq : q∈Ioo (0.09:ℝ) 1)
    (V : 0<(officialData q m).2.2.2) : (officialData q m).2.1=transfer q m := by
  have Q : q∈Ioo (0:ℝ) 1 := ⟨by linarith [hq.1],hq.2⟩
  let x0 := q
  let x1 := m
  let x2 := ((1:ℚ):ℝ)
  let x3 := ((2:ℚ):ℝ)
  let x5 := ((9.55:ℚ):ℝ)
  let x6 := ((0.2224:ℚ):ℝ)
  let x7 := ((0.03:ℚ):ℝ)
  let x8 := ((0.97:ℚ):ℝ)
  let x9 := ((0.25:ℚ):ℝ)
  let x10 := ((0.125:ℚ):ℝ)
  let x11 := Real.log x3
  let x13 := x0 * x0
  let x16 := h x1
  let x17 := h x0
  let x26 := h x9
  let x27 := h x10
  let x28 := x7 * x26
  let x29 := x8 * x27
  let x30 := x28 + x29
  let x31 := x30 / x11
  let x32 := x7 * x9
  let x33 := x8 * x10
  let x34 := x32 + x33
  let x35 := x2 + x6
  let x36 := x34 * x35
  let x37 := x36 / x6
  let x38 := x37 - x2
  let x39 := x5 + x38
  let x40 := x39 - x31
  let x41 := x1 / x0
  let x43 := x41 * x17
  let x44 := x16 - x43
  let x148 := ((0:ℚ):ℝ)
  let x149 := x2 - x0
  let x150 := Real.log x149
  let x151 := x148 - x150
  let x152 := x2 - x13
  let x153 := Real.log x152
  let x154 := x153 / x0
  let x155 := x151 + x154
  let x156 := ((0:ℚ):ℝ)
  let x157 := x9 * x0
  let x158 := x2 - x157
  let x159 := Real.log x158
  let x160 := x156 - x159
  let x161 := ((0:ℚ):ℝ)
  let x162 := x10 * x0
  let x163 := x2 - x162
  let x164 := Real.log x163
  let x165 := x161 - x164
  let x166 := x7 * x160
  let x167 := x8 * x165
  let x168 := x166 + x167
  let x169 := x168 / x155
  let x170 := x2 - x9
  let x171 := x0 * x170
  let x172 := x9 + x171
  let x173 := x9 / x172
  let x174 := Real.log x173
  let x175 := x9 * x174
  let x176 := x2 - x9
  let x177 := x2 - x9
  let x178 := x2 - x172
  let x179 := x177 / x178
  let x180 := Real.log x179
  let x181 := x176 * x180
  let x182 := x175 + x181
  let x183 := x2 - x10
  let x184 := x0 * x183
  let x185 := x10 + x184
  let x186 := x10 / x185
  let x187 := Real.log x186
  let x188 := x10 * x187
  let x189 := x2 - x10
  let x190 := x2 - x10
  let x191 := x2 - x185
  let x192 := x190 / x191
  let x193 := Real.log x192
  let x194 := x189 * x193
  let x195 := x188 + x194
  let x196 := x7 * x182
  let x197 := x8 * x195
  let x198 := x196 + x197
  let x199 := x198 / x155
  let x200 := x2 - x9
  let x201 := x200 * x200
  let x202 := x201 * x201
  let x203 := x13 * x202
  let x204 := x9 * x0
  let x205 := x2 - x204
  let x206 := x205 * x205
  let x207 := x203 / x206
  let x208 := x2 - x10
  let x209 := x208 * x208
  let x210 := x209 * x209
  let x211 := x13 * x210
  let x212 := x10 * x0
  let x213 := x2 - x212
  let x214 := x213 * x213
  let x215 := x211 / x214
  let x216 := x7 * x207
  let x217 := x8 * x215
  let x218 := x216 + x217
  let x219 := x218 / x155
  let x220 := ((0.09:ℚ):ℝ)
  let x221 := h x0
  let x222 := x221 / x0
  let x223 := h x220
  let x224 := x223 / x220
  let x225 := x224 - x222
  let x226 := ((0.5:ℚ):ℝ)
  let x227 := x220 / x0
  let x228 := x2 - x227
  let x229 := x220 / x151
  let x230 := x229 * x225
  let x231 := x228 - x230
  let x232 := x226 * x231
  let x233 := x0 * x220
  let x234 := h x233
  let x235 := x234 / x233
  let x236 := h x13
  let x237 := x236 / x13
  let x238 := x235 - x237
  let x239 := ((0:ℚ):ℝ)
  let x240 := x239 - x153
  let x241 := x0 * x151
  let x242 := x240 / x241
  let x243 := x242 * x225
  let x244 := x238 - x243
  let x245 := x232 / x244
  let x246 := x2 - x1
  let x247 := x1 * x246
  let x248 := x44 / x3
  let x249 := x247 - x248
  let x250 := x0 / x151
  let x251 := x250 * x249
  let x252 := x1 + x251
  let x253 := x40 * x252
  let x254 := x199 - x169
  let x255 := x1 * x254
  let x256 := x169 + x255
  let x257 := x3 * x256
  let x258 := x253 - x257
  let x259 := x219 * x249
  let x260 := x258 + x259
  let x261 := x260 - x245
  change x261 = transfer q m
  change (0:ℝ) < x249 at V
  dsimp only [x0,x1,x2,x3,x5,x6,x7,x8,x9,x10,x11,x13,x16,x17,x26,x27,x28,x29,x30,x31,x32,x33,x34,x35,x36,x37,x38,x39,x40,x41,x43,x44,x148,x149,x150,x151,x152,x153,x154,x155,x156,x157,x158,x159,x160,x161,x162,x163,x164,x165,x166,x167,x168,x169,x170,x171,x172,x173,x174,x175,x176,x177,x178,x179,x180,x181,x182,x183,x184,x185,x186,x187,x188,x189,x190,x191,x192,x193,x194,x195,x196,x197,x198,x199,x200,x201,x202,x203,x204,x205,x206,x207,x208,x209,x210,x211,x212,x213,x214,x215,x216,x217,x218,x219,x220,x221,x222,x223,x224,x225,x226,x227,x228,x229,x230,x231,x232,x233,x234,x235,x236,x237,x238,x239,x240,x241,x242,x243,x244,x245,x246,x247,x248,x249,x250,x251,x252,x253,x254,x255,x256,x257,x258,x259,x260,x261] at V ⊢
  have M : 0≤m*(1-m)-(bitEntropy m-m*bitEntropy q/q)/2 := by
    rw [be_eq_h,be_eq_h]
    convert V.le using 1 <;> ring
  unfold transfer floor
  rw [max_eq_right M]
  unfold mixedTangent
  rw [arityKL0,arityKL0,arityKL1 (1/4) q (by norm_num) Q,arityKL1 (1/8) q (by norm_num) Q]
  simp only [histPrice,sourceT,sourceν,sourceA,sourceΓ,sourceS,be_eq_h,← FranklV22ShiftLateScalar.h_eq_bin,
    mixedC,FranklV22YZEarlyCountCurvature.hardC,FranklV22YZEarlyCountCurvature.srcDen,
    hingeSharp,hingeU,pooledV,L,A0,be_eq_h,pow_two]
  ring_nf



theorem actual_early_upper_original_law {ι : Type*} [Fintype ι]
    (q m : ℝ) (w x : ι→ℝ)
    (Q : Holds ⟨0.8524,0.91324⟩ q) (M : Holds ⟨0.6112,0.91324⟩ m)
    (hmq : m≤q) (he : 0.295≤m*bitEntropy q/q)
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (hfit : ∑ i,w i*bitEntropy (x i)=m*bitEntropy q/q) :
    0<literalEarlyLaw q m w x := by
  have QL := Q.1
  have QU := Q.2
  have ML := M.1
  have MU := M.2
  norm_num at QL QU ML MU
  have Q' : q∈Ioo (0.09:ℝ) 1 := ⟨by linarith,by linarith⟩
  have M' : m∈Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have e' : 0.295≤m/q*h q := by
    rw [be_eq_h] at he
    convert he using 1 <;> ring
  have K := FranklV22YZEarlyDirectedFull.actual_original_early_upper_band q m Q M hmq e'
  apply actual_early_law_from_paid_scalar q m w x Q' M' hmq hx hw hw1 hm hfit
  rw [← officialFit_eq_literal q m,← officialTransfer_eq_literal q m Q' K.2]
  simpa [paid,exactContrast,A0,be_eq_h] using K.1


theorem actual_B5_high_early_bracket {ι J : Type*} [Fintype ι] [Fintype J]
    (q m : ℝ) (w x : ι→ℝ) (v : J→ℝ) (cell : J→ι→ι→ℝ) (α g BR : ℝ)
    (Q : Holds ⟨0.8524,0.91324⟩ q) (M : Holds ⟨0.6112,0.91324⟩ m)
    (hmq : m≤q) (he : 0.295≤m*bitEntropy q/q)
    (hx : ∀ i,x i∈Icc 0 1) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) (hm : ∑ i,w i*x i=m)
    (hfit : ∑ i,w i*bitEntropy (x i)=m*bitEntropy q/q)
    (hv : ∀ j,0≤v j) (hcell : ∀ j i k,0≤cell j i k)
    (hcell1 : ∀ j,∑ k,∑ i,cell j i k=1)
    (hprod : ∀ i k,∑ j,v j*cell j i k=w i*w k)
    (hα : 0≤α) (hg : 0≤g) (hBR : 0≤BR) :
    let H (a : ℝ) := ∑ j,v j*binEntropy
      (∑ k,∑ i,cell j i k*FranklV22YZEarlyCountSlope.kernel a (x i) (x k))
    let e := m*bitEntropy q/q
    let u := ∑ j,w j*(∑ i,w i*bitEntropy (x j*x i))
    0<paperEarlyDelta m e u (0.03*H (1/4)+0.97*H (1/8)) α g
      +0.01746*(bitEntropy m-e)+(∑ i,w i*(0.50*max 0 (0.09-x i)))+0.000072+BR := by
  dsimp only
  exact (actual_early_upper_original_law q m w x Q M hmq he hx hw hw1 hm hfit).trans_le
    (actual_earlyLaw_le_paper_early_bracket q m w x _ α g BR
      (actual_pooled_coarse_Jensen w x v cell hx hv hcell hcell1 hprod) hα hg hBR)

end FranklV22YZEarlyNumericalFidelity
#print axioms FranklV22YZEarlyNumericalFidelity.actual_B5_high_early_bracket
#print axioms FranklV22YZEarlyNumericalFidelity.actual_early_upper_original_law
