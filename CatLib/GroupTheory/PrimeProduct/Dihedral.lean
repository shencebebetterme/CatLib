/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:04:07 +08:00
-/
module

public import CatLib.GroupTheory.PrimeProduct.Translations
public import CatLib.GroupTheory.Dihedral.Cyclic

/-! # The nonabelian group of order twice an odd prime -/

@[expose] public section
namespace CatLib.PrimeProduct
open scoped Classical

theorem dihedral_of_twice_prime {q : ℕ} (prime : q.Prime) (large : 2 < q)
    {G : Type} [Group G] [Finite G] (card : Nat.card G = 2*q) (nonab : ¬ IsMulCommutative G) :
    Nonempty (DihedralGroup q ≃* G) := by
  let : Fact q.Prime := ⟨prime⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨D⟩ := exists_frame large card nonab
  have idx : D.R.index = 2 := by
    have e := D.R.index_mul_card
    rw [D.cr,card] at e
    exact Nat.eq_of_mul_eq_mul_right prime.pos e
  obtain ⟨f⟩ := Dihedral.cyclic (n := q)
  refine (GeneralizedDihedral.exists_iso idx D.label ?_).map (fun e => f.symm.trans e)
  intro x out
  have sqK : (D.projection x)^2 = 1 := (congrArg ((D.projection x)^·) D.ck.symm).trans pow_card_eq_one'
  have sqS : (D.scale x)^2 = 1 := by
    rw [← D.scale_proj,← map_pow,← Subgroup.coe_pow,sqK,Subgroup.coe_one,map_one]
  have neg : (D.scale x).val = -1 := by
    have h : (D.scale x).val^2 = 1 := congrArg Units.val sqS
    exact (sq_eq_one_iff.mp h).resolve_left fun h => out ((D.scale_iff x).mp (Units.ext h))
  apply D.affine_ext
  · rw [sq,(D.parts x x).1,neg,neg_one_mul,add_neg_cancel]
    exact (D.zero ▸ D.shift_r 0).symm
  rw [map_pow,sqS,map_one]

end CatLib.PrimeProduct
