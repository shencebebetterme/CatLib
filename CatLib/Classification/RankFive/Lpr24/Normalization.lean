/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:02:25 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Five.Vertex
public import CatLib.FusionCategory.FSymbol.Five.Support
public import CatLib.Models.RankFive.Verification

/-!
# Vertex bases for the dimension-twenty-four LPR rules

The 34 non-unit vertices have 30 independent rescalings on associators.
Four vertices (122, 134, 222 and 333) stay fixed. Scalar blocks and
short pentagon refutations show that every pivot and every Laurent
coordinate used below is a unit, without a positivity hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Lpr24
open FSymbol Five
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

abbrev Data := Solution (table .lpr24)

/-- Normalize the entries using the indicated vertices, from right to left. -/
def pivots : Plan :=
  [(134242,442),(234032,342),(143130,331),(134140,441),(333044,340),(233042,430),(133242,432),
   (333323,332),(134443,444),(343133,343),(133344,433),(233334,334),(122120,221),(223303,220),
   (132344,324),(312342,423),(124324,243),(123324,234),(132443,424),(323133,323),(231434,244),
   (223323,233),(311340,413),(313444,314),(134344,443),(113304,143),(112202,110),(331434,344),
   (212022,212),(133443,434)]

theorem pivots_triangular : triangular pivots = true := by decide +kernel

def scalarBlocks : List ℕ :=
  [112202,113304,121222,122120,122222,123324,123423,124324,132344,132443,133041,133242,133344,
   133443,134140,134242,134344,134443,143130,143232,211220,212022,213324,214323,221012,221102,
   231344,231434,233042,233132,234032,244032,311340,312342,313444,314343,323044,323133,331224,
   331434,332123,333044,333133,341103,341433,343133,423043,431344,433043,441223]

def base : Support := ⟨[0],1 :: scalarBlocks⟩

/-- To rule out a vanishing entry, force the signed consequences in
sequence. A final 0 records the contradiction at the stated pentagon. -/
def deductions : Support.Proof :=
  [(223303,
     [(-223304,212332034),(0,223310312)]),
   (223323,
     [(222200,222330233),(0,222340233)]),
   (233231,
     [(-233241,123322312),(0,223301412)]),
   (233232,
     [(0,223322321)]),
   (233334,
     [(223423,122332234),(-234433,233143343),(-333324,233343243),(233333,233313332),
      (-333234,233313342),(333322,333322314),(-334233,233403332),(-234343,123432434),
      (234333,223430333),(0,333432332)]),
   (233333,
     [(233343,223330333),(243333,213332343),(223324,212332234),(0,223332333)]),
   (233343,
     [(333233,233323331),(233241,123322312),(-433233,233324331),(-423233,423323333),
      (-244333,231434333),(-443324,244333043),(0,443322313)]),
   (333323,
     [(-433303,233334033),(-343303,323334033),(233433,123332434),(-333413,233343133),
      (-344403,341340143),(-343304,343140343),(-343300,334333003),(343302,343310313),(0,343330332)]),
   (232333,
     [(232343,223230333),(242343,223232433),(0,231233423)]),
   (333332,
     [(243333,213332343),(-333342,233333323),(333322,333312323),(223413,122332034),
      (333413,233343133),(323433,323343133),(0,333342323)]),
   (333333,
     [(243333,213332343),(-333343,233333333),(-333322,333312333),(0,333332333)]),
   (333334,
     [(243230,213322310),(333234,233323340),(0,333333342)]),
   (333343,
     [(233433,123332434),(0,233333433)]),
   (333421,
     [(-433301,233334014),(-433302,423334012),(433303,233334033),(0,433334023)]),
   (334323,
     [(224313,221331043),(-334313,233433133),(0,332432133)])]

private theorem verified : Support.verifies (table .lpr24) base deductions = true := by
  decide +kernel

def nonzeros := (base.extendBy deductions).nonzeros

variable (P : Data)

theorem nonzero (i : ℕ) (e : nonzeros.contains i = true) : P.val i ≠ 0 := by
  have h : base.Holds P := by
    constructor
    · simp [base]
    · simp [base,scalarBlocks]
      repeat' constructor
      all_goals apply P.single; decide +kernel
  exact (h.deduce verified).2 i (List.contains_iff_mem.mp e)

def Fixed := ∀ p ∈ pivots, P.val p.1 = 1

theorem fixed_gauge : ∃ (g : Gauge) (u : UnitalGauge 0 g), Fixed (P.rescale g u) := by
  apply P.normalize pivots pivots_triangular
  have c : ∀ p ∈ pivots, nonzeros.contains p.1 = true := by decide +kernel
  exact fun p h => nonzero P p.1 (c p h)

end CatLib.RankFive.Lpr24
