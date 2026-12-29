/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:56:47 +08:00
-/
module

public import CatLib.GroupTheory.PrimeProduct.Centerless
public import CatLib.Models.RankFive.AffineGroups

/-! # Identifying the affine groups of orders twenty and twenty-one

For each order the smaller prime-power subgroup is abelian. In the
absence of a center its embedding in the automorphism group of the
translation subgroup determines the entire group.
-/

@[expose] public section
namespace CatLib.RankFive
open PrimeProduct

private theorem faithful20 : Function.Injective affine20Action := by
  have test : ∀ i j : Multiplicative (ZMod 4),
      (affine20Action i) (Multiplicative.ofAdd 1) =
        (affine20Action j) (Multiplicative.ofAdd 1) → i = j := by decide +kernel
  exact fun i j h => test i j (congrArg (fun f : MulAut (Multiplicative (ZMod 5)) =>
    f (Multiplicative.ofAdd 1)) h)

private theorem faithful21 : Function.Injective frobenius21Action := by
  have test : ∀ i j : Multiplicative (ZMod 3),
      (frobenius21Action i) (Multiplicative.ofAdd 1) =
        (frobenius21Action j) (Multiplicative.ofAdd 1) → i = j := by decide +kernel
  exact fun i j h => test i j (congrArg (fun f : MulAut (Multiplicative (ZMod 7)) =>
    f (Multiplicative.ofAdd 1)) h)

variable {G : Type*} [Group G] [Finite G]

theorem affine20_of_centerless (order : Nat.card G = 20)
    (z : Subsingleton (Subgroup.center G)) : Nonempty (Affine20 ≃* G) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨K,k⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := 2) (by rw [order]; decide)
  let := IsPGroup.isMulCommutative_of_card_eq_prime_sq k
  obtain ⟨P,n,p,prod⟩ := small_complement (by decide : Nat.Prime 5) K
    (by rw [order,k]; decide) (by rw [k]; decide)
  exact semidirect_of_centerless prod z affine20Action faithful20
    ((Nat.card_zmod 4).trans k.symm) ((Nat.card_zmod 5).trans p.symm) (by rw [p]; decide)

theorem frobenius21_of_centerless (order : Nat.card G = 21)
    (z : Subsingleton (Subgroup.center G)) : Nonempty (Frobenius21 ≃* G) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨K,k⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 3 (n := 1) (by rw [order]; decide)
  rw [pow_one] at k
  let := isCyclic_of_prime_card k
  obtain ⟨P,n,p,prod⟩ := small_complement (by decide : Nat.Prime 7) K
    (by rw [order,k]) (by rw [k]; decide)
  exact semidirect_of_centerless prod z frobenius21Action faithful21
    ((Nat.card_zmod 3).trans k.symm) ((Nat.card_zmod 7).trans p.symm) (by rw [p]; decide)

end CatLib.RankFive
