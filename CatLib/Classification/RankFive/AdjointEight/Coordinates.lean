/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:56:18 +08:00
-/
module

public import CatLib.Classification.RankFive.AdjointEight.Normalization
public import CatLib.FusionCategory.FSymbol.Five.Propagation

/-!
# Local coordinates for the level-eight recoupling matrices

The rotation of the trivalent vertex is trivial by the nonzero central
entry in the generator block. The other coefficients needed in the local
pentagons are Laurent monomials in seven entries of the normalized table.
The order of exponents is `b, c, w, y, z, l, d`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.AdjointEight
open FSymbol.Five
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096

namespace Cube
variable (P : Data)

abbrev b := P.val 222200
abbrev c := P.val 111100
abbrev v := P.val 111110
abbrev w := P.val 111211
abbrev x := P.val 111111
abbrev y := P.val 111222
abbrev z := P.val 111221
abbrev l := P.val 111122
abbrev d := P.val 121433

abbrev Powers := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def powers (i : ℕ) : Powers :=
  if [111100,111110,113304,113314,122110,122314,133130,211210,211230].contains i then (0,1,0,0,0,0,0) else
  if [112201,112203,121213,121231,123211,212113,221101,221103,223301].contains i then (1,-1,0,0,0,0,0) else
  if [111112,111211,112111,112313,113213,121323,123121,233311].contains i then (0,0,1,0,0,0,0) else
  if [121433,123031,211432,213032].contains i then (0,0,0,0,0,0,1) else
  if [112202,221102].contains i then (0,0,0,0,-1,0,0) else
  if [112213,223311].contains i then (1,-1,1,0,0,0,0) else
  if [113212,124222].contains i then (0,0,1,0,-1,0,0) else
  if [122120,211220].contains i then (0,1,0,0,1,0,0) else
  if [131324,133120].contains i then (-1,2,0,0,0,0,-1) else
  if [222200,222204].contains i then (1,0,0,0,0,0,0) else
  if i == 111120 then (-1,2,0,0,0,0,0) else
  if i == 111122 then (0,0,0,0,0,1,0) else
  if i == 111221 then (0,0,0,0,1,0,0) else
  if i == 111222 then (0,0,0,1,0,0,0) else
  if i == 121211 then (1,-1,0,0,0,1,0) else
  if i == 123131 then (0,0,1,0,0,0,1) else
  if i == 133121 then (-1,1,1,0,0,0,-1) else
  if i == 212112 then (0,0,0,1,-1,0,0) else
  if i == 222201 then (1,-1,0,0,-1,0,0) else
  (0,0,0,0,0,0,0)

def starts : List ℕ :=
  [1,222200,111100,111110,111211,111222,111221,111122,121433] ++ pivots.map Prod.fst

def propagation : Schedule :=
  [(111011,111110110),(113304,111430134),(134221,114422201),(222204,222420224),
   (211432,111142323),(211210,121111002),(122110,111210110),(124312,112442023),
   (231012,113102121),(111112,111111012),(112112,111111022),(114313,111441033),
   (122314,111230134),(113314,111330134),(213032,213443012),(112201,112222001),
   (211012,121111020),(113302,111430132),(112111,111111021),(122111,112211110),
   (121112,121211120),(113303,111430133),(113213,111421233),(112203,112222043),
   (112313,111231134),(123031,111302321),(123211,111320121),(111120,112110210),
   (221101,221120120),(121231,113120321),(123121,111311221),(222201,112222011),
   (211112,121111021),(133130,113310310),(121213,111120123),(131324,112130234),
   (121323,111131223),(133120,112310210),(223301,112332012),(212113,121221031),
   (121211,121111220),(211230,111122301),(122120,212222001),(211220,212222010),
   (221102,211111012),(123131,112311310),(112213,111121123),(221103,112112032),
   (133121,113311210),(223311,122332013),(112202,112210210),(221012,222120220),
   (212112,211111022),(233311,133332114),(113212,111221032),(124222,111421232)]

private theorem valid : FSymbol.Five.valid (table .adjointSU2Level8) powers starts propagation = true :=
  by decide +kernel

def localEntries := starts ++ propagation.map Prod.fst

def monomial (u : Powers) : ℂ :=
  b P ^ u.1 * c P ^ u.2.1 * w P ^ u.2.2.1 * y P ^ u.2.2.2.1 * z P ^ u.2.2.2.2.1 *
    l P ^ u.2.2.2.2.2.1 * d P ^ u.2.2.2.2.2.2

end Cube

open Cube

variable {P : Data}

theorem Rigid.w_ne (r : Rigid P) : w P ≠ 0 := r.nonzero _ (by decide +kernel)
theorem Rigid.x_ne (r : Rigid P) : x P ≠ 0 := r.nonzero _ (by decide +kernel)
theorem Rigid.y_ne (r : Rigid P) : y P ≠ 0 := r.nonzero _ (by decide +kernel)
theorem Rigid.z_ne (r : Rigid P) : z P ≠ 0 := r.nonzero _ (by decide +kernel)
theorem Rigid.l_ne (r : Rigid P) : l P ≠ 0 := r.nonzero _ (by decide +kernel)
theorem Rigid.d_ne (r : Rigid P) : d P ≠ 0 := r.nonzero _ (by decide +kernel)
theorem Rigid.c_ne (r : Rigid P) : c P ≠ 0 := r.1
theorem Rigid.b_ne (r : Rigid P) : b P ≠ 0 := r.2.1

namespace Fixed
variable (h : Fixed P) (r : Rigid P)

include h in
theorem pivot (i j : ℕ) (hi : (i,j) ∈ pivots) : P.val i = 1 := h _ hi

include h r

theorem rotation : P.val 111011 = 1 := by
  have a : P.val 111101 * P.val 111111 =
      P.val 111011 * P.val 111101 * P.val 111111 + 0 := P.sparse 111111011
  rw [h.pivot 111101 110 (by decide +kernel),one_mul,mul_one,add_zero] at a
  exact mul_right_cancel₀ r.x_ne (a.symm.trans (one_mul _).symm)

theorem v_eq : v P = c P := by
  have a : P.val 1 * P.val 111100 =
      P.val 111101 * P.val 111110 * P.val 111011 + 0 := P.sparse 111110110
  rw [P.val_one,h.pivot 111101 110 (by decide +kernel),h.rotation r,one_mul,one_mul,
    mul_one,add_zero] at a
  exact a.symm

omit h in
private theorem nonzero (u : Powers) : monomial P u ≠ 0 := by
  simp only [monomial,ne_eq,mul_eq_zero]
  simp [zpow_ne_zero _ r.b_ne,zpow_ne_zero _ r.c_ne,zpow_ne_zero _ r.w_ne,
    zpow_ne_zero _ r.y_ne,zpow_ne_zero _ r.z_ne,zpow_ne_zero _ r.l_ne,zpow_ne_zero _ r.d_ne]

omit h in
private theorem additive (u t : Powers) : monomial P (u + t) = monomial P u * monomial P t := by
  simp only [monomial,Prod.fst_add,Prod.snd_add,zpow_add₀ r.b_ne,zpow_add₀ r.c_ne,
    zpow_add₀ r.w_ne,zpow_add₀ r.y_ne,zpow_add₀ r.z_ne,zpow_add₀ r.l_ne,zpow_add₀ r.d_ne]
  ac_rfl

private theorem initial_values : ∀ i ∈ starts, P.val i = monomial P (powers i) := by
  have fixed : ∀ p ∈ pivots, powers p.1 = (0,0,0,0,0,0,0) := by decide +kernel
  simp only [starts,List.mem_append,List.mem_map]
  rintro i (hi | ⟨p,hp,rfl⟩)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num [powers,monomial,show P.val 111110 = P.val 111100 from h.v_eq r,
      b,c,w,y,z,l,d]
  · rw [h p hp,fixed p hp]
    simp [monomial]

theorem entry (i : ℕ) (u : Powers) (hi : localEntries.contains i = true ∧ powers i = u) :
    P.val i = monomial P u := by
  rw [← hi.2]
  exact P.propagate (nonzero r) (additive r) starts propagation Cube.valid
    (h.initial_values r) i (List.contains_iff_mem.mp hi.1)

end Fixed
end CatLib.RankFive.AdjointEight
