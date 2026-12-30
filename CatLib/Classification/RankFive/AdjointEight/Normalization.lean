/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:52:49 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Five.Support
public import CatLib.FusionCategory.FSymbol.Five.Vertex
public import CatLib.Models.RankFive.Verification

/-!
# Trivalent bases for the adjoint level-eight fusion rule

Write a six-digit index for a recoupling coefficient as in `FSymbol.Five`.
The three zigzag coefficients of the noninvertible labels are nonzero
by rigidity. Together with the scalar associator blocks these force the
pivots below. Reading the pairs from right to left gives a triangular
choice of bases at 32 of the 36 non-unit vertices.
-/

@[expose] public section
namespace CatLib.RankFive.AdjointEight
open FSymbol Five
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

abbrev Data := Solution (table .adjointSU2Level8)

/-- The entries on which exact pairings give the zigzag equations. -/
def Rigid (P : Data) : Prop :=
  P.val 111100 ≠ 0 ∧ P.val 222200 ≠ 0 ∧ P.val 333300 ≠ 0

variable {P : Data}

theorem Rigid.rescale (h : Rigid P) (g : Gauge) (u : UnitalGauge 0 g) :
    Rigid (P.rescale g u) :=
  ⟨P.val_ne_rescale g u h.1,P.val_ne_rescale g u h.2.1,P.val_ne_rescale g u h.2.2⟩

/-- The second index of a pair is the vertex used for fixing the first. -/
def pivots : Plan :=
  [(232022,232),(142232,322),(133322,332),(133031,331),(131122,312),(122423,223),
   (122021,221),(333122,321),(113122,231),(114223,132),(433410,431),(334401,330),
   (144130,341),(244220,440),(242022,422),(224402,242),(112423,224),(112021,220),
   (411430,413),(114403,143),(333411,314),(321431,323),(311431,313),(212022,212),
   (123413,233),(121011,211),(113413,133),(111322,213),(112221,222),(111102,121),
   (111101,110),(111212,111)]

theorem pivots_triangular : triangular pivots = true := by decide +kernel

def scalarBlocks : List ℕ :=
  [111011,111322,112021,112423,113122,113413,114223,114313,114403,121011,121433,122021,
   122423,123031,123413,124132,124222,124312,131122,131433,132021,133031,133322,134041,
   134131,134221,141233,141333,141433,142132,142232,142332,143031,143131,143231,144130,
   211012,211432,212022,212422,213032,213412,214133,214223,214313,221012,221432,222422,
   223032,223412,224042,224132,224222,224312,224402,231012,231432,232022,232422,233032,
   233412,234131,234221,234311,241123,241223,241323,242022,242122,242222,242322,242422,
   243121,244220,311122,311431,312023,312421,313033,313322,314043,314133,314223,321431,
   322421,324222,324312,331013,331322,333122,333411,334221,334401,341113,341213,342212,
   343211,343311,344310,411232,411331,411430,412133,412232,412331,413034,413133,413232,
   414133,421123,421222,421321,422024,422123,422222,422321,422420,423123,423222,423321,
   424222,431014,431113,431212,432113,432212,433212,433311,433410,441103,442202,443301,
   444400]

def initial : Support := ⟨[0],1 :: 111100 :: 222200 :: 333300 :: scalarBlocks⟩

/-- Each list starts with the negation of its claim. A signed step follows
from the indicated pentagon, with zero denoting a contradiction. -/
def deductions : Support.Proof :=
  [(111101,[(0,111110110)]),
   (111102,[(0,111210110)]),
   (111110,[(0,111110110)]),
   (222240,[(0,224220420)]),
   (222242,[(0,222222402)]),
   (133140,[(0,114310410)]),
   (313143,[(0,131313430)]),
   (322320,[(0,232222003)]),
   (111120,[(0,112110210)]),
   (331124,[(0,143113240)]),
   (111111,[(111112,111101101),(111211,111111012),(111221,111131212),(112111,111111021),
     (112203,112310210),(121213,111120123),(121112,112111132),(0,111111112)]),
   (111122,[(-121211,112112012),(111112,111100121),(111121,111102101),(-111211,111111221),
     (0,111120101)]),
   (111211,[(-111121,111111210),(0,111120111)]),
   (111212,[(0,111131212)]),
   (111221,[(0,111120112)]),
   (111222,[(-111112,111110122),(0,111111012)]),
   (112221,[(-121231,111122321),(211230,211223410),(0,111122301)])]

private theorem verified : Support.verifies (table .adjointSU2Level8) initial deductions = true :=
  by decide +kernel

def nonzeros := (initial.extendBy deductions).nonzeros

theorem Rigid.nonzero (h : Rigid P) (i : ℕ) (e : nonzeros.contains i = true) :
    P.val i ≠ 0 := by
  have b : initial.Holds P := by
    refine ⟨by simp [initial], ?_⟩
    simp only [initial,List.forall_mem_cons]
    refine ⟨by simp,h.1,h.2.1,h.2.2,?_⟩
    simp only [scalarBlocks,List.forall_mem_cons]
    repeat' constructor
    all_goals first | (apply P.single; decide +kernel) | simp
  exact (b.deduce verified).2 i (List.contains_iff_mem.mp e)

def Fixed (P : Data) : Prop := ∀ p ∈ pivots, P.val p.1 = 1

theorem Rigid.fixed_gauge (h : Rigid P) :
    ∃ (g : Gauge) (u : UnitalGauge 0 g), Fixed (P.rescale g u) := by
  apply P.normalize pivots pivots_triangular
  have c : ∀ p ∈ pivots, nonzeros.contains p.1 = true := by decide +kernel
  exact fun p hp => h.nonzero p.1 (c p hp)

end CatLib.RankFive.AdjointEight
