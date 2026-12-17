/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:54:39 +08:00
-/
module

public import CatLib.GroupTheory.SimpleIndexBound

/-! # The finite list of orders in Howlett–Isaacs §2

The cyclic Sylow argument depends only on the group order. The list
uses the ATLAS names and orders as in the GAP Character Table Library.
Each entry pairs a group order with the prime used in the proof.

The result applies to *any* nonabelian simple group of a listed order.
Identification of particular group models and their orders is separate.
-/

@[expose] public section
namespace CatLib

universe w

/-- The 26 sporadic orders and the 14 small Lie-type orders of
Howlett–Isaacs, *On groups of central type*, pp. 556–557, each
paired with its smallest prime divisor of multiplicity one. -/
def howlettIsaacsTable : List (ℕ × ℕ) :=
  [ -- Sporadic groups, in ATLAS order.
    (7920, 5), -- M11
    (95040, 5), -- M12
    (443520, 5), -- M22
    (10200960, 5), -- M23
    (244823040, 5), -- M24
    (44352000, 7), -- HS
    (898128000, 7), -- McL
    (495766656000, 7), -- Co3
    (42305421312000, 7), -- Co2
    (4157776806543360000, 11), -- Co1
    (604800, 7), -- J2
    (448345497600, 7), -- Suz
    (64561751654400, 7), -- Fi22
    (4089470473293004800, 7), -- Fi23
    (1255205709190661721292800, 11), -- Fi24'
    (4030387200, 17), -- He
    (273030912000000, 7), -- HN
    (90745943887872000, 13), -- Th
    (4154781481226426191177580544000000, 11), -- B
    (808017424794512875886459904961710757005754368000000000, 17), -- M
    (175560, 3), -- J1
    (460815505920, 5), -- ON
    (51765179004000000, 7), -- Ly
    (50232960, 5), -- J3
    (86775571046077562880, 5), -- J4
    (145926144000, 7), -- Ru
    -- Small groups of Lie type from the table on p. 557.
    (168, 3), -- L2(7)
    (660, 3), -- L2(11)
    (20160, 5), -- L3(4)
    (1451520, 5), -- S6(2)
    (4585351680, 5), -- O7(3)
    (25920, 5), -- S4(3)
    (174182400, 7), -- O8+(2)
    (3311126603366400, 13), -- F4(2)
    (4245696, 7), -- G2(3)
    (251596800, 7), -- G2(4)
    (3265920, 5), -- U4(3)
    (9196830720, 5), -- U6(2)
    (29120, 5), -- Sz(8)
    (76532479683774853939200, 11)] -- 2E6(2)

/-- Lean verifies the numerical hypotheses of Lemma 2.2 for every
row, including the four exceptions to the larger-prime test. -/
theorem howlettIsaacsTable_valid :
    ∀ row ∈ howlettIsaacsTable, row.2.Prime ∧ row.2 ∣ row.1 ∧
      ¬ row.2 ^ 2 ∣ row.1 ∧ ¬ row.1 ∣ row.2.factorial / 2 := by
  decide +kernel

/-- Theorem 2.1 of Howlett–Isaacs for the forty orders handled by
their numerical calculation. -/
theorem howlettIsaacs_of_table {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (nonab : ¬ IsMulCommutative S)
    (card : Nat.card S ∈ howlettIsaacsTable.map Prod.fst) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card S ∧ SatisfiesMp.{w} S p ∧ SatisfiesCp S p := by
  obtain ⟨⟨n, p⟩, mem, h⟩ := List.mem_map.mp card
  change n = _ at h
  subst n
  obtain ⟨prime, dvd, sq, fac⟩ := howlettIsaacsTable_valid _ mem
  exact ⟨p, prime, dvd, howlettIsaacs_of_factorial nonab prime sq fac⟩

end CatLib
