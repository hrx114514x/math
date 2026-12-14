import Suite.FranklV22YZEarlyOrientationSymbolic
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZEarlyHighOrientationLayout
open FranklV22YZEarlyDirectedFull
open FranklV22YZEarlyOrientationSymbolic
open FranklV22ShiftEntropyConcave (h)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def opMap : Op→FranklV22YZEarlyOrientationTile.Op
  | .add=>.add | .sub=>.sub | .mul=>.mul | .div=>.div | .log=>.log | .ent=>.ent

private def lookup {α : Type*} (d : α) : List α → ℕ → α
  | [], _ => d
  | a::_, 0 => a
  | _::as, n+1 => lookup d as n

private def step (xs : List E) : Instr→E
  | .q => .q | .m => .m | .const c => .c c
  | .apply op i j => .app (opMap op) (lookup (.c 0) xs i) (lookup (.c 0) xs j)

def run : List Instr→List E→List E
  | [], xs => xs
  | i::is, xs => run is (step xs i :: xs)

private theorem eval_lookup (q m : ℝ) (xs : List E) (i : ℕ) :
    eval q m (lookup (.c 0) xs i) = lookup 0 (xs.map (eval q m)) i := by
  induction xs generalizing i with
  | nil => norm_num [lookup,eval]
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

open Lean Meta in
elab "high_lookup%" : term =>
  mkConstWithFreshMVarLevels (Name.str (Name.str (Name.num `_private.Suite.FranklV22YZEarlyDirectedFull 0)
    "FranklV22YZEarlyDirectedFull") "getOr")

private theorem lookup_eq {α : Type*} (d : α) (xs : List α) (i : ℕ) :
    lookup d xs i = high_lookup% d xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem run_symbol_sound (q m : ℝ) (is : List Instr) (xs : List E) :
    (run is xs).map (eval q m) = runR q m is (xs.map (eval q m)) := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih =>
    rw [run,ih,List.map_cons,runR]
    congr 1
    apply congrArg (fun a=>a::xs.map (eval q m))
    cases i with
    | q => rfl
    | m => rfl
    | const c => rfl
    | apply op i j =>
      change operation (opMap op) (eval q m (lookup (.c 0) xs i)) (eval q m (lookup (.c 0) xs j)) = _
      rw [eval_lookup,eval_lookup,lookup_eq,lookup_eq]
      cases op <;> rfl


private def outputs : E×E×E×E :=
  let z := run official []
  ⟨lookup (.c 0) z 114,lookup (.c 0) z 0,lookup (.c 0) z 218,lookup (.c 0) z 12⟩

theorem official_read_symbolic (q m : ℝ) :
    let Z := outputs
    officialData q m=⟨eval q m Z.1,eval q m Z.2.1,eval q m Z.2.2.1,eval q m Z.2.2.2⟩ := by
  let z := run official []
  let f := eval q m
  have Z : z.map f=runR q m official [] := run_symbol_sound q m _ []
  unfold officialData outputs
  rw [← Z]
  simp only [←lookup_eq, f, z, eval_lookup]

private def exactTree : E×E×E×E :=
  let x0 := E.q
  let x1 := E.m
  let x2 := E.c 1
  let x3 := E.c 2
  let x4 := E.c 0.6112
  let x5 := E.c 9.55
  let x6 := E.c 0.2224
  let x7 := E.c 0.03
  let x8 := E.c 0.97
  let x9 := E.c 0.25
  let x10 := E.c 0.125
  let x11 := E.app .log x3 x3
  let x12 := E.app .mul x4 x4
  let x13 := E.app .mul x0 x0
  let x14 := E.app .mul x1 x1
  let x15 := E.app .ent x4 x4
  let x16 := E.app .ent x1 x1
  let x17 := E.app .ent x0 x0
  let x18 := E.app .ent x12 x12
  let x19 := E.app .ent x13 x13
  let x20 := E.c 0.5
  let x21 := E.app .sub x20 x12
  let x22 := E.app .sub x4 x12
  let x23 := E.app .div x21 x22
  let x24 := E.c 0.014
  let x25 := E.app .sub x23 x24
  let x26 := E.app .ent x9 x9
  let x27 := E.app .ent x10 x10
  let x28 := E.app .mul x7 x26
  let x29 := E.app .mul x8 x27
  let x30 := E.app .add x28 x29
  let x31 := E.app .div x30 x11
  let x32 := E.app .mul x7 x9
  let x33 := E.app .mul x8 x10
  let x34 := E.app .add x32 x33
  let x35 := E.app .add x2 x6
  let x36 := E.app .mul x34 x35
  let x37 := E.app .div x36 x6
  let x38 := E.app .sub x37 x2
  let x39 := E.app .add x5 x38
  let x40 := E.app .sub x39 x31
  let x41 := E.app .div x1 x0
  let x42 := E.app .mul x41 x41
  let x43 := E.app .mul x41 x17
  let x44 := E.app .sub x16 x43
  let x45 := E.app .mul x42 x19
  let x46 := E.app .sub x45 x43
  let x47 := E.app .sub x18 x15
  let x48 := E.app .sub x46 x47
  let x49 := E.app .add x0 x0
  let x50 := E.app .mul x49 x9
  let x51 := E.app .mul x0 x0
  let x52 := E.app .mul x3 x9
  let x53 := E.app .sub x2 x52
  let x54 := E.app .mul x51 x53
  let x55 := E.app .add x50 x54
  let x56 := E.app .ent x55 x55
  let x57 := E.app .add x0 x0
  let x58 := E.app .mul x57 x10
  let x59 := E.app .mul x0 x0
  let x60 := E.app .mul x3 x10
  let x61 := E.app .sub x2 x60
  let x62 := E.app .mul x59 x61
  let x63 := E.app .add x58 x62
  let x64 := E.app .ent x63 x63
  let x65 := E.app .mul x7 x56
  let x66 := E.app .mul x8 x64
  let x67 := E.app .add x65 x66
  let x68 := E.app .mul x42 x67
  let x69 := E.app .mul x3 x41
  let x70 := E.app .sub x2 x41
  let x71 := E.app .mul x69 x70
  let x72 := E.app .mul x9 x0
  let x73 := E.app .ent x72 x72
  let x74 := E.app .mul x10 x0
  let x75 := E.app .ent x74 x74
  let x76 := E.app .mul x7 x73
  let x77 := E.app .mul x8 x75
  let x78 := E.app .add x76 x77
  let x79 := E.app .mul x71 x78
  let x80 := E.app .add x68 x79
  let x81 := E.app .mul x3 x31
  let x82 := E.app .sub x81 x2
  let x83 := E.app .mul x44 x82
  let x84 := E.app .add x4 x4
  let x85 := E.app .mul x84 x9
  let x86 := E.app .mul x4 x4
  let x87 := E.app .mul x3 x9
  let x88 := E.app .sub x2 x87
  let x89 := E.app .mul x86 x88
  let x90 := E.app .add x85 x89
  let x91 := E.app .ent x90 x90
  let x92 := E.app .add x4 x4
  let x93 := E.app .mul x92 x10
  let x94 := E.app .mul x4 x4
  let x95 := E.app .mul x3 x10
  let x96 := E.app .sub x2 x95
  let x97 := E.app .mul x94 x96
  let x98 := E.app .add x93 x97
  let x99 := E.app .ent x98 x98
  let x100 := E.app .mul x7 x91
  let x101 := E.app .mul x8 x99
  let x102 := E.app .add x100 x101
  let x103 := E.app .sub x102 x15
  let x104 := E.app .add x83 x103
  let x105 := E.app .add x104 x16
  let x106 := E.app .mul x48 x38
  let x107 := E.app .sub x105 x106
  let x108 := E.app .ent x14 x14
  let x109 := E.app .sub x108 x45
  let x110 := E.app .mul x109 x31
  let x111 := E.app .add x80 x110
  let x112 := E.app .sub x107 x111
  let x113 := E.app .ent x14 x14
  let x114 := E.app .mul x25 x1
  let x115 := E.app .sub x2 x25
  let x116 := E.app .mul x115 x14
  let x117 := E.app .add x114 x116
  let x118 := E.app .ent x117 x117
  let x119 := E.app .mul x25 x16
  let x120 := E.app .sub x118 x119
  let x121 := E.app .sub x2 x25
  let x122 := E.app .mul x121 x113
  let x123 := E.app .sub x120 x122
  let x124 := E.app .mul x25 x4
  let x125 := E.app .sub x2 x25
  let x126 := E.app .mul x125 x12
  let x127 := E.app .add x124 x126
  let x128 := E.app .ent x127 x127
  let x129 := E.app .mul x25 x15
  let x130 := E.app .sub x128 x129
  let x131 := E.app .sub x2 x25
  let x132 := E.app .mul x131 x18
  let x133 := E.app .sub x130 x132
  let x134 := E.app .sub x123 x133
  let x135 := E.app .mul x6 x134
  let x136 := E.app .add x48 x135
  let x137 := E.app .mul x5 x136
  let x138 := E.app .sub x137 x112
  let x139 := E.c 0.01746
  let x140 := E.app .mul x44 x139
  let x141 := E.app .add x138 x140
  let x142 := E.app .sub x2 x41
  let x143 := E.c 0.045
  let x144 := E.app .mul x142 x143
  let x145 := E.app .add x141 x144
  let x146 := E.c 0.000072
  let x147 := E.app .add x145 x146
  let x148 := E.c 0
  let x149 := E.app .sub x2 x0
  let x150 := E.app .log x149 x149
  let x151 := E.app .sub x148 x150
  let x152 := E.app .sub x2 x13
  let x153 := E.app .log x152 x152
  let x154 := E.app .div x153 x0
  let x155 := E.app .add x151 x154
  let x156 := E.c 0
  let x157 := E.app .mul x9 x0
  let x158 := E.app .sub x2 x157
  let x159 := E.app .log x158 x158
  let x160 := E.app .sub x156 x159
  let x161 := E.c 0
  let x162 := E.app .mul x10 x0
  let x163 := E.app .sub x2 x162
  let x164 := E.app .log x163 x163
  let x165 := E.app .sub x161 x164
  let x166 := E.app .mul x7 x160
  let x167 := E.app .mul x8 x165
  let x168 := E.app .add x166 x167
  let x169 := E.app .div x168 x155
  let x170 := E.app .sub x2 x9
  let x171 := E.app .mul x0 x170
  let x172 := E.app .add x9 x171
  let x173 := E.app .div x9 x172
  let x174 := E.app .log x173 x173
  let x175 := E.app .mul x9 x174
  let x176 := E.app .sub x2 x9
  let x177 := E.app .sub x2 x9
  let x178 := E.app .sub x2 x172
  let x179 := E.app .div x177 x178
  let x180 := E.app .log x179 x179
  let x181 := E.app .mul x176 x180
  let x182 := E.app .add x175 x181
  let x183 := E.app .sub x2 x10
  let x184 := E.app .mul x0 x183
  let x185 := E.app .add x10 x184
  let x186 := E.app .div x10 x185
  let x187 := E.app .log x186 x186
  let x188 := E.app .mul x10 x187
  let x189 := E.app .sub x2 x10
  let x190 := E.app .sub x2 x10
  let x191 := E.app .sub x2 x185
  let x192 := E.app .div x190 x191
  let x193 := E.app .log x192 x192
  let x194 := E.app .mul x189 x193
  let x195 := E.app .add x188 x194
  let x196 := E.app .mul x7 x182
  let x197 := E.app .mul x8 x195
  let x198 := E.app .add x196 x197
  let x199 := E.app .div x198 x155
  let x200 := E.app .sub x2 x9
  let x201 := E.app .mul x200 x200
  let x202 := E.app .mul x201 x201
  let x203 := E.app .mul x13 x202
  let x204 := E.app .mul x9 x0
  let x205 := E.app .sub x2 x204
  let x206 := E.app .mul x205 x205
  let x207 := E.app .div x203 x206
  let x208 := E.app .sub x2 x10
  let x209 := E.app .mul x208 x208
  let x210 := E.app .mul x209 x209
  let x211 := E.app .mul x13 x210
  let x212 := E.app .mul x10 x0
  let x213 := E.app .sub x2 x212
  let x214 := E.app .mul x213 x213
  let x215 := E.app .div x211 x214
  let x216 := E.app .mul x7 x207
  let x217 := E.app .mul x8 x215
  let x218 := E.app .add x216 x217
  let x219 := E.app .div x218 x155
  let x220 := E.c 0.09
  let x221 := E.app .ent x0 x0
  let x222 := E.app .div x221 x0
  let x223 := E.app .ent x220 x220
  let x224 := E.app .div x223 x220
  let x225 := E.app .sub x224 x222
  let x226 := E.c 0.5
  let x227 := E.app .div x220 x0
  let x228 := E.app .sub x2 x227
  let x229 := E.app .div x220 x151
  let x230 := E.app .mul x229 x225
  let x231 := E.app .sub x228 x230
  let x232 := E.app .mul x226 x231
  let x233 := E.app .mul x0 x220
  let x234 := E.app .ent x233 x233
  let x235 := E.app .div x234 x233
  let x236 := E.app .ent x13 x13
  let x237 := E.app .div x236 x13
  let x238 := E.app .sub x235 x237
  let x239 := E.c 0
  let x240 := E.app .sub x239 x153
  let x241 := E.app .mul x0 x151
  let x242 := E.app .div x240 x241
  let x243 := E.app .mul x242 x225
  let x244 := E.app .sub x238 x243
  let x245 := E.app .div x232 x244
  let x246 := E.app .sub x2 x1
  let x247 := E.app .mul x1 x246
  let x248 := E.app .div x44 x3
  let x249 := E.app .sub x247 x248
  let x250 := E.app .div x0 x151
  let x251 := E.app .mul x250 x249
  let x252 := E.app .add x1 x251
  let x253 := E.app .mul x40 x252
  let x254 := E.app .sub x199 x169
  let x255 := E.app .mul x1 x254
  let x256 := E.app .add x169 x255
  let x257 := E.app .mul x3 x256
  let x258 := E.app .sub x253 x257
  let x259 := E.app .mul x219 x249
  let x260 := E.app .add x258 x259
  let x261 := E.app .sub x260 x245
  ⟨x147,x261,x43,x249⟩

private theorem exactTree_agrees : outputs=exactTree := by native_decide

noncomputable def exactHighRaw (q m : ℝ) : ℝ×ℝ×ℝ×ℝ :=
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
  let x39 := x5 + x38
  let x40 := x39 - x31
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
  ⟨x147,x261,x43,x249⟩

theorem exact_high_record_arithmetic (q m : ℝ) : officialData q m=exactHighRaw q m := by
  rw [official_read_symbolic,exactTree_agrees]
  rfl

end FranklV22YZEarlyHighOrientationLayout
#print axioms FranklV22YZEarlyHighOrientationLayout.exact_high_record_arithmetic
