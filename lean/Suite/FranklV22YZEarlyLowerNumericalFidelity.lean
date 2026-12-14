import Suite.FranklV22YZEarlyNumericalFidelity
import Suite.FranklV22YZEarlyOrientationTile
import Suite.FranklV22YZEarlyOrientationSourceProof
import Suite.FranklV22YZEarlyLowerOrientationLayout
import Suite.FranklV22YZEarlyHighOrientationLayout

namespace FranklV22YZEarlyLowerNumericalFidelity
open FranklV22YZEarlyOrientationPairMoments
open Real Set
open scoped BigOperators
open FranklV22YZEarlyOrientationTile
open FranklV22YZEarlyOrientationSourceProof
open FranklV22YZEarlyLowerOrientationLayout
open FranklV22YZEarlyHighOrientationLayout
open FranklV22YZEarlyRawTransfer
open FranklV22YZEarlyOrientationVariational
open FranklV22YZEarlyOrientationMomentGuard
open FranklV22YZEarlyOrientationMomentPayment
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22ShiftEntropyConcave (h)
open FranklV10MaskedConstants (bitEntropy)

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

private theorem be_eq_h (z : ℝ) : bitEntropy z=h z := by
  rw [bitEntropy_eq_bin,FranklV22ShiftLateScalar.h_eq_bin]

private theorem sourceρ_one_add (m : ℝ) (hm : 0<m) : 1+sourceρ m=2/(1+m) := by
  unfold sourceρ
  field_simp [show 1+m≠0 by linarith]
  ring

private theorem original_l_expansion (q m A M : ℝ) (hm : 0<m) :
    let Q := quadraticCoef (actualT0 q m) (actualD q m) (q*q)
    let J := linearCoef (actualT0 q m) (sourceρ m) (actualD q m) (q*q)
    let c₁ := A*actualD q m
    let c₂ := A*(Q-J)
    let c₃ := A*Q
    lOri q m A M = 2*c₁*(m+m*m-2*m*q)/(1+m)-2*c₂*m*q-
      2*c4ori q m A M*(m*(q-m))/(m*m)+4*c₃*m*(q*q)*q := by
  dsimp only
  unfold lOri moveL
  rw [sourceρ_one_add m hm]
  field_simp [show 1+m≠0 by linarith,hm.ne']
  ring

theorem orientation_checker_semantic_fidelity (q m : ℝ)
    (hm : 0.6112≤m) (hmq : m≤q) (hq : q∈Ioo (0.09:ℝ) 1)
    (V0 : 0<(recordOutputs q m).2.2.2.2.2.2) :
    let Rec := recordOutputs q m
    Rec.1 = fitted q m+sourceA*orientationFitPay q m (sourceρ m)-c4ori q m sourceA histPrice*(q-m)^2 ∧
    Rec.2.1 = transfer q m-sourceMomentCost q 0.48 (m*(q-m))
      (original_low_up q m (m*bitEntropy q/q)) (kOri q m sourceA histPrice) (lOri q m sourceA histPrice) ∧
    Rec.2.2.1 = roi q m sourceA histPrice ∧
    Rec.2.2.2.1 = kOri q m sourceA histPrice := by
  rw [exact_record_arithmetic] at V0 ⊢
  have m0 : 0<m := by linarith
  have T := original_tilted_at_sq q m hm hmq hq.2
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
  let x42 := x41 * x41
  let x43 := x41 * x17
  let x44 := x16 - x43
  let x262 := ((0:ℚ):ℝ)
  let x263 := x2 - x1
  let x264 := x2 + x1
  let x265 := x263 / x264
  let x266 := x3 * x1
  let x267 := x2 + x41
  let x268 := x266 / x267
  let x269 := x2 - x268
  let x270 := x2 - x0
  let x271 := x2 + x0
  let x272 := x270 / x271
  let x273 := x0 - x1
  let x274 := x2 - x0
  let x275 := x1 * x274
  let x276 := x273 / x275
  let x277 := x3 + x276
  let x278 := Real.log x277
  let x279 := x278 / x13
  let x280 := x265 - x272
  let x281 := x279 * x280
  let x282 := Real.log x272
  let x283 := Real.log x269
  let x284 := x282 - x283
  let x285 := x272 * x284
  let x286 := x2 - x272
  let x287 := x2 - x272
  let x288 := Real.log x287
  let x289 := x2 - x269
  let x290 := Real.log x289
  let x291 := x288 - x290
  let x292 := x286 * x291
  let x293 := x285 + x292
  let x294 := x13 * x13
  let x295 := x293 / x294
  let x296 := x3 * x13
  let x297 := x296 * x295
  let x298 := x281 - x297
  let x299 := x2 - x13
  let x300 := x3 * x299
  let x301 := x300 * x295
  let x302 := x301 + x281
  let x303 := x279 * x265
  let x304 := x303 / x1
  let x305 := x302 + x304
  let x306 := x305 * x31
  let x307 := x306 / x3
  let x308 := x40 - x307
  let x309 := x279 * x31
  let x310 := x295 - x298
  let x311 := x310 * x31
  let x312 := x295 * x31
  let x313 := x309 * x309
  let x314 := ((8:ℚ):ℝ)
  let x315 := x314 * x308
  let x316 := x313 / x315
  let x317 := x0 - x1
  let x318 := x1 * x317
  let x319 := x3 * x309
  let x320 := x2 + x1
  let x321 := x319 / x320
  let x322 := x321 + x311
  let x323 := x1 * x1
  let x324 := x316 / x323
  let x325 := x322 + x324
  let x326 := x3 * x309
  let x327 := x1 * x1
  let x328 := x1 + x327
  let x329 := x3 * x1
  let x330 := x329 * x0
  let x331 := x328 - x330
  let x332 := x326 * x331
  let x333 := x2 + x1
  let x334 := x332 / x333
  let x335 := x3 * x311
  let x336 := x335 * x1
  let x337 := x336 * x0
  let x338 := x334 - x337
  let x339 := x3 * x316
  let x340 := x339 * x318
  let x341 := x1 * x1
  let x342 := x340 / x341
  let x343 := x338 - x342
  let x344 := ((4:ℚ):ℝ)
  let x345 := x344 * x312
  let x346 := x345 * x1
  let x347 := x346 * x13
  let x348 := x347 * x0
  let x349 := x343 + x348
  let x350 := ((0.088906:ℚ):ℝ)
  let x351 := x44 / x3
  let x352 := x351 - x318
  let x353 := x2 - x0
  let x354 := x1 * x353
  let x355 := x2 - x350
  let x356 := x350 * x355
  let x357 := x354 - x356
  let x358 := min x352 x357
  let x359 := max x262 x358
  let x360 := x325 * x359
  let x361 := x360 - x349
  let x362 := x3 * x361
  let x363 := x2 - x0
  let x364 := x362 / x363
  let x365 := x325 * x318
  let x366 := x365 + x349
  let x367 := ((0.48:ℚ):ℝ)
  let x368 := x366 / x367
  let x369 := max x262 x364
  let x370 := max x369 x368
  let x371 := x2 - x42
  let x372 := Real.log x269
  let x373 := Real.log x265
  let x374 := x372 - x373
  let x375 := x269 * x374
  let x376 := x2 - x269
  let x377 := x2 - x269
  let x378 := Real.log x377
  let x379 := x2 - x265
  let x380 := Real.log x379
  let x381 := x378 - x380
  let x382 := x376 * x381
  let x383 := x375 + x382
  let x384 := x371 * x383
  let x385 := x2 - x13
  let x386 := x42 * x385
  let x387 := Real.log x272
  let x388 := Real.log x265
  let x389 := x387 - x388
  let x390 := x272 * x389
  let x391 := x2 - x272
  let x392 := x2 - x272
  let x393 := Real.log x392
  let x394 := x2 - x265
  let x395 := Real.log x394
  let x396 := x393 - x395
  let x397 := x391 * x396
  let x398 := x390 + x397
  let x399 := x386 * x398
  let x400 := x384 + x399
  have C2 : x2=(1:ℝ) := by norm_num [x2]
  have C3 : x3=(2:ℝ) := by norm_num [x3]
  have C8 : x314=(8:ℝ) := by norm_num [x314]
  have CS : x367=(0.48:ℝ) := by norm_num [x367]
  have rho : x265=sourceρ m := by simp only [x265,x263,x264,C2,x1,sourceρ]
  have tau : x269=actualT0 q m := by simp only [x269,x268,x266,x267,x41,C2,C3,x1,x0,actualT0]
  have eta : x272=actualT1 q := by simp only [x272,x270,x271,C2,x0,actualT1]
  have d : x279=actualD q m := by
    simp only [x279,x278,x277,x276,x275,x274,x273,x13,x0,x1,C2,C3,actualD,actualShift]
  have alpha : x31=sourceA := by
    simp only [x31,x30,x29,x28,x27,x26,x11,x7,x8,x9,x10,C3,sourceA,be_eq_h]
    norm_num
  have hist : x40=histPrice := by
    simp only [x40,x39,x38,x37,x36,x35,x34,x33,x32,x5,x6,x7,x8,x9,x10,C2,alpha,
      histPrice,sourceT,sourceν,sourceΓ,sourceS]
    norm_num
  have KQ : x295=quadraticCoef (actualT0 q m) (actualD q m) (q*q) := by
    simp only [x295,x294,x293,x292,x291,x290,x289,x288,x287,x286,x285,x284,x283,x282,
      x13,x0,eta,tau,C2,quadraticCoef,T,KL,pow_two]
  have LJ : x298=linearCoef (actualT0 q m) (sourceρ m) (actualD q m) (q*q) := by
    simp only [x298,x281,x280,x297,x296,x13,x0,C3,rho,eta,d,KQ,linearCoef,T]
  have RR : x308=roi q m sourceA histPrice := by
    simp only [x308,x307,x306,x305,x304,x303,x302,x301,x300,x299,x281,x280,
      x13,x0,x1,C3,C2,rho,eta,d,KQ,alpha,hist,roi,linearCoef,T]
    generalize quadraticCoef (actualT0 q m) (actualD q m) (q*q) = Q
    generalize histPrice = M
    generalize sourceA = A
    generalize actualD q m = d'
    generalize sourceρ m = ρ
    generalize actualT1 q = t
    ring
  have C4 : x316=c4ori q m sourceA histPrice := by
    simp only [x316,x315,x313,x309,RR,C8,d,alpha,c4ori,pow_two]
    rw [mul_comm (actualD q m) sourceA]
  have KK : x325=kOri q m sourceA histPrice := by
    simp only [x325,x324,x323,x322,x321,x320,x319,x311,x310,x309,C2,C3,x1,
      C4,KQ,LJ,d,alpha,kOri,moveK]
    rw [sourceρ_one_add m m0]
    generalize quadraticCoef (actualT0 q m) (actualD q m) (q*q) = Q
    generalize linearCoef (actualT0 q m) (sourceρ m) (actualD q m) (q*q) = J
    generalize c4ori q m sourceA histPrice = C
    generalize actualD q m = D
    generalize sourceA = A
    ring
  have LL : x349=lOri q m sourceA histPrice := by
    simp only [x349,x348,x347,x346,x345,x344,x343,x342,x341,x340,x339,x338,x337,x336,x335,
      x334,x333,x332,x331,x330,x329,x328,x327,x326,x318,x317,x312,x311,x310,x309,x13,x0,x1,
      C2,C3,C4,KQ,LJ,d,alpha]
    rw [original_l_expansion q m sourceA histPrice m0]
    norm_num only [x344,Rat.cast_ofNat]
    generalize quadraticCoef (actualT0 q m) (actualD q m) (q*q) = Q
    generalize linearCoef (actualT0 q m) (sourceρ m) (actualD q m) (q*q) = J
    generalize c4ori q m sourceA histPrice = C
    generalize actualD q m = D
    generalize sourceA = A
    ring
  have UU : x359=original_low_up q m (m*bitEntropy q/q) := by
    simp only [x359,x358,x357,x356,x355,x354,x353,x352,x351,x350,x318,x317,x44,x43,x41,x17,x16,
      x262,x1,x0,C2,C3,original_low_up,be_eq_h]
    norm_num
    congr 2 <;> ring
  have MM : x370=sourceMomentCost q 0.48 (m*(q-m))
      (original_low_up q m (m*bitEntropy q/q)) (kOri q m sourceA histPrice)
      (lOri q m sourceA histPrice) := by
    simp only [x370,x369,x368,x366,x365,x364,x363,x362,x361,x360,x318,x317,
      x262,x0,x1,C2,C3,CS,KK,LL,UU,sourceMomentCost]
    norm_num
    rw [max_assoc]
  have OP : x400=orientationFitPay q m (sourceρ m) := by
    simp only [x400,x399,x398,x397,x396,x395,x394,x393,x392,x391,x390,x389,x388,x387,
      x386,x385,x384,x383,x382,x381,x380,x379,x378,x377,x376,x375,x374,x373,x372,x371,x42,
      x13,x41,x0,x1,C2,tau,eta,rho,orientationFitPay,KL,pow_two]
  have F0 : (exactHighRaw q m).1=fitted q m := by
    rw [←exact_high_record_arithmetic]
    exact FranklV22YZEarlyNumericalFidelity.officialFit_eq_literal q m
  have S0 : (exactHighRaw q m).2.1=transfer q m := by
    rw [←exact_high_record_arithmetic]
    apply FranklV22YZEarlyNumericalFidelity.officialTransfer_eq_literal q m hq
    rw [exact_high_record_arithmetic]
    exact V0
  refine ⟨?_,?_,?_,?_⟩
  · change (exactHighRaw q m).1+
         (x400*x31-x316*((q-m)*(q-m)))=_
    rw [F0,OP,alpha,C4,pow_two]
    rw [mul_comm (orientationFitPay q m (sourceρ m)) sourceA]
    abel
  · change (exactHighRaw q m).2.1-x370=_
    rw [S0,MM]
  · exact RR
  · exact KK


end FranklV22YZEarlyLowerNumericalFidelity
#print axioms FranklV22YZEarlyLowerNumericalFidelity.orientation_checker_semantic_fidelity
