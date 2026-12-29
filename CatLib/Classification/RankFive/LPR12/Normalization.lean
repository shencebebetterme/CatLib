/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:53:30 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Five.Vertex
public import CatLib.Models.RankFive.Verification

/-!
# Fixing the vertex bases of the dimension-twelve modification

The 26 non-unit trivalent vertices carry a 22-dimensional gauge action.
We normalize 22 coefficients successively. Nineteen are scalar blocks.
For the three remaining pivots and two further coefficients needed below,
the short arguments here prove nonvanishing without any unitarity assumption.
Numbers refer to the registry order and the conventions in
`FSymbol.Five.Symbols`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.LPR12
open FSymbol Five
set_option maxHeartbeats 1200000

abbrev Data := Solution (table .lpr12)

/-- Read from the right, each pair uses a fresh vertex to normalize an entry. -/
def pivots : Plan :=
  [(224442,444),(144140,441),(224043,440),(124233,243),(214234,342),(142243,423),
   (222244,422),(124332,343),(243023,242),(143243,433),(223240,432),(123434,334),
   (212433,234),(123130,331),(231102,230),(211230,312),(222311,213),(122434,324),
   (132120,320),(112203,132),(114404,110),(414044,414)]

theorem pivots_triangular : triangular pivots = true := by decide +kernel

variable (P : Data)

private theorem nz_223240 : P.val 223240 ≠ 0 := by
  intro h
  have u : P.val 143243 * P.val 223210 = P.val 224412 * P.val 223240 * P.val 243023 + 0 :=
    P.sparse 224321430
  have v : P.val 1 * P.val 1 = P.val 322201 * P.val 313022 * P.val 223210 +
      (P.val 322204 * P.val 343022 * P.val 223240 + 0) := P.sparse 322300202
  have nz : P.val 143243 ≠ 0 := P.single (by decide +kernel)
  simp [h,nz] at u
  simp [h,u] at v

private theorem nz_224442 : P.val 224442 ≠ 0 := by
  intro h
  have u : P.val 441444 * P.val 224442 = P.val 224443 * P.val 231442 * P.val 241234 + 0 :=
    P.sparse 224144442
  have v : P.val 444144 * P.val 224142 = P.val 224442 * P.val 224142 * P.val 244224 +
      (P.val 224443 * P.val 234142 * P.val 244234 + 0) := P.sparse 224414442
  have nz : P.val 231442 ≠ 0 := P.single (by decide +kernel)
  have nz' : P.val 241234 ≠ 0 := P.single (by decide +kernel)
  replace u := u.symm
  simp [h,nz,nz'] at u
  exact mul_ne_zero (P.single (i:=444144) (by decide +kernel))
    (P.single (i:=224142) (by decide +kernel))
    (by simpa [h,u] using v)

theorem nz_222314 : P.val 222314 ≠ 0 := by
  intro h
  have u : P.val 124332 * P.val 222311 = P.val 222314 * P.val 244331 * P.val 224142 + 0 :=
    P.sparse 222431321
  have v : P.val 122031 * P.val 221013 = P.val 222311 * P.val 212033 * P.val 222311 +
      (P.val 222314 * P.val 242033 * P.val 222341 + 0) := P.sparse 222201313
  have nz : P.val 124332 ≠ 0 := P.single (by decide +kernel)
  simp [h,nz] at u
  exact mul_ne_zero (P.single (i:=122031) (by decide +kernel))
    (P.single (i:=221013) (by decide +kernel)) (by simpa [h,u] using v)

theorem nz_222344 : P.val 222344 ≠ 0 := by
  intro h
  have u : P.val 422434 * P.val 224442 = P.val 222344 * P.val 242432 * P.val 222244 + 0 :=
    P.sparse 222244342
  have v : P.val 422434 * P.val 224443 = P.val 222341 * P.val 212433 * P.val 222314 +
      (P.val 222344 * P.val 242433 * P.val 222344 + 0) := P.sparse 222244343
  have w : P.val 423134 * P.val 224142 = P.val 222341 * P.val 213132 * P.val 223214 +
      (P.val 222344 * P.val 243132 * P.val 223244 + 0) := P.sparse 222314342
  have nz : P.val 212433 ≠ 0 := P.single (by decide +kernel)
  simp [h,nz_224442 P] at u
  replace v := v.symm
  simp [u,h,nz,nz_222314 P] at v
  exact mul_ne_zero (P.single (i:=423134) (by decide +kernel))
    (P.single (i:=224142) (by decide +kernel)) (by simpa [h,v] using w)

private theorem nz_222311 : P.val 222311 ≠ 0 := by
  intro h
  have v : P.val 0 * P.val 0 = P.val 222311 * P.val 212033 * P.val 222314 +
      (P.val 222314 * P.val 242033 * P.val 222344 + 0) := P.sparse 222201343
  have nz : P.val 242033 ≠ 0 := P.single (by decide +kernel)
  replace v := v.symm
  simp [h,nz,nz_222314 P,nz_222344 P] at v

def Fixed := ∀ p ∈ pivots, P.val p.1 = 1

theorem fixed_gauge : ∃ (g : Gauge) (u : UnitalGauge 0 g), Fixed (P.rescale g u) := by
  apply P.normalize pivots pivots_triangular
  simp [pivots,nz_223240 P,nz_224442 P,nz_222311 P]
  repeat' constructor
  all_goals apply P.single; decide +kernel

end CatLib.RankFive.LPR12
