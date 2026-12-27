/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1163–1164.
-/
module

public import CatLib.Topology.Homotopy.Basepoint
public import CatLib.Topology.Homotopy.PiFinite
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

/-! # Homotopy cardinality on π-finite spaces

The weights are positive finite products, and changing a base point within its
component transports the homotopy groups by an equivalence.
-/

open HomotopyGroup

namespace Topology

variable {X : Type*} [TopologicalSpace X]

/-- The weight does not change along a path. -/
theorem homotopyWeight_eq_of_joined {x x' : X} (h : Joined x x') :
    homotopyWeight X x = homotopyWeight X x' :=
  finprod_congr fun i => by rw [Nat.card_congr (transportEquiv h.somePath (i + 1))]

/-- The weight at the chosen point of the component of `x` is the weight at `x`. -/
theorem homotopyWeight_out (x : X) :
    homotopyWeight X (ZerothHomotopy.mk x).out = homotopyWeight X x :=
  homotopyWeight_eq_of_joined (Quotient.mk_out (s := pathSetoid X) x)

/-- A finite groupoid is one of every higher degree. -/
theorem IsPiFiniteOfLevel.mono {m n : ℕ} (h : IsPiFiniteOfLevel m X) (hmn : m ≤ n) :
    IsPiFiniteOfLevel n X :=
  ⟨fun k x hk => h.subsingleton_homotopyGroup k x (hmn.trans_lt hk), h.finite_zerothHomotopy,
    h.finite_homotopyGroup⟩

/-- Above the degree of a finite groupoid the groups have one element. -/
theorem card_homotopyGroup_eq_one {n i : ℕ} (h : IsPiFiniteOfLevel n X) (x : X) (hi : n ≤ i) :
    Nat.card (π_ (i + 1) X x) = 1 :=
  Nat.card_eq_one_iff_unique.2
    ⟨h.subsingleton_homotopyGroup (i + 1) x (Nat.lt_succ_of_le hi), ⟨1⟩⟩

/-- The order of a group of positive degree of a finite groupoid is non-zero. -/
theorem card_homotopyGroup_ne_zero {n : ℕ} (h : IsPiFiniteOfLevel n X) (x : X) (i : ℕ) :
    Nat.card (π_ (i + 1) X x) ≠ 0 := by
  have := h.finite_homotopyGroup (i + 1) x i.succ_pos
  exact Nat.card_pos.ne'

/-- On a π-finite space only finitely many groups at a point are non-trivial. -/
theorem IsPiFinite.finite_setOf_card_ne_one (h : IsPiFinite X) (x : X) :
    {i : ℕ | Nat.card (π_ (i + 1) X x) ≠ 1}.Finite := by
  obtain ⟨n, hn⟩ := h
  exact (Set.finite_lt_nat n).subset fun i hi =>
    Nat.lt_of_not_le fun hle => hi (card_homotopyGroup_eq_one hn x hle)

/-- The weight as a finite product. -/
theorem homotopyWeight_eq_prod {n N : ℕ} (h : IsPiFiniteOfLevel n X) (hN : n ≤ N) (x : X) :
    homotopyWeight X x =
      ∏ i ∈ Finset.range N, (Nat.card (π_ (i + 1) X x) : ℚ) ^ ((-1 : ℤ) ^ (i + 1)) := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  refine Nat.lt_of_not_le fun hle => hi ?_
  simp only [card_homotopyGroup_eq_one h x (hN.trans hle), Nat.cast_one, one_zpow]

/-- The weight of a π-finite space is positive. -/
theorem homotopyWeight_pos (h : IsPiFinite X) (x : X) : 0 < homotopyWeight X x := by
  obtain ⟨n, hn⟩ := h
  rw [homotopyWeight_eq_prod hn le_rfl]
  exact Finset.prod_pos fun i _ =>
    zpow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (card_homotopyGroup_ne_zero hn x i))) _

/-- The homotopy cardinality of a nonempty π-finite space is positive. -/
theorem IsPiFinite.homotopyCardinality_pos [Nonempty X] (h : IsPiFinite X) :
    0 < homotopyCardinality X := by
  obtain ⟨n, hX⟩ := h
  have := hX.finite_zerothHomotopy
  let _ := Fintype.ofFinite (ZerothHomotopy X)
  rw [homotopyCardinality, finsum_eq_sum_of_fintype]
  exact Finset.sum_pos (fun c _ => homotopyWeight_pos ⟨n, hX⟩ c.out) Finset.univ_nonempty

/-- For a finite homotopy 1-type the weight is the inverse order of the loop group. -/
theorem IsPiFiniteOfLevel.weight_one (h : IsPiFiniteOfLevel 1 X) (x : X) :
    homotopyWeight X x = 1 / (Nat.card (FundamentalGroup X x) : ℚ) := by
  rw [homotopyWeight_eq_prod h le_rfl]
  simp [Nat.card_congr (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x))]

end Topology
