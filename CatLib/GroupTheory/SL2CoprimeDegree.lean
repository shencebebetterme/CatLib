/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:25:34 +08:00
-/
module

public import CatLib.GroupTheory.PSL2Order
import CatLib.GroupTheory.SolvableRadical
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Coprime permutation degrees for central quotients of SL₂

At a point fixed by the upper translations, distinct lower translations
give distinct images. Indeed, the entire upper root group and even one
nonidentity lower translation generate SL₂. A solvable point stabilizer
therefore gives a degree bound without a list of subgroups.
-/

public section
namespace CatLib.SL2Section

open Matrix Subgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable {F S : Type*} [Field F] [Group S]

local notation "u" => SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1)
local notation "v" => SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0)

/-- A lower translation and the upper root group give both root groups
by conjugation with an anti-diagonal matrix. -/
theorem eq_top_of_lower (K : Subgroup SL(2,F)) (upper : ∀ a : F, u a ∈ K)
    {t : F} (nt : t ≠ 0) (lower : v t ∈ K) : K = ⊤ := by
  let w := v t * u (-t⁻¹) * v t
  have hw : w ∈ K := K.mul_mem (K.mul_mem lower (upper _)) lower
  have all (c : F) : v c ∈ K := by
    have swap : v c * w = w * u (-c / t ^ 2) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [w, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] <;>
        field_simp <;> ring_nf <;> simp
    exact (K.mul_mem_cancel_right hw).mp (swap.symm ▸ K.mul_mem hw (upper _))
  apply top_unique
  intro A _
  refine SL2.transvection_induction (fun g => g ∈ K) ?_ (fun _ _ => K.mul_mem) A
  intro i j hij c
  fin_cases i
  · obtain rfl : j = 1 := by fin_cases j <;> tauto
    exact upper c
  · obtain rfl : j = 0 := by fin_cases j <;> tauto
    exact all c

variable [Finite F]

/-- A solvable stabilizer in a coset action cannot contain the projective
image of SL₂ over a field with at least four elements. -/
theorem proper_stabilizer (f : SL(2,F) →* S) (cent : f.ker ≤ center SL(2,F))
    (hF : 4 ≤ Nat.card F) (J : Subgroup S) (sol : Group.IsSolvable J) (x : S ⧸ J) :
    (MulAction.stabilizer S x).comap f ≠ ⊤ := by
  have : Group.IsSolvable (MulAction.stabilizer S x) := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S ((1 : S) : S ⧸ J) x
    rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]
    exact Group.isSolvable_of_surjective ((MulAut.conj g).toMonoidHom.subgroupMap_surjective J)
  have : Group.IsSolvable f.ker :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective cent)
  let K := (MulAction.stabilizer S x).comap f
  have : Group.IsSolvable K := solvable_comap f _
  let π := QuotientGroup.mk' (center SL(2,F))
  have proper := PSL2Prime.proper_of_solvable hF (K.map π)
    (Group.isSolvable_of_surjective (π.subgroupMap_surjective K))
  intro top
  change K = ⊤ at top
  rw [top] at proper
  exact proper (map_top_of_surjective π (QuotientGroup.mk'_surjective _))

/-- A solvable subgroup of index coprime to the field size has index
at least the field size. The ambient group may be any finite group
containing a central quotient of SL₂. -/
theorem solvable_degree_coprime [Finite S] (f : SL(2,F) →* S) (cent : f.ker ≤ center SL(2,F))
    (hF : 4 ≤ Nat.card F) (J : Subgroup S) (sol : Group.IsSolvable J)
    (cop : (Nat.card F).Coprime J.index) : Nat.card F ≤ J.index := by
  let := Fintype.ofFinite F
  obtain ⟨p, _, n, hp, card⟩ := FiniteField.card' F
  rw [← Nat.card_eq_fintype_card] at card
  have : Fact p.Prime := ⟨hp⟩
  have pg : IsPGroup p (Multiplicative F) := IsPGroup.of_card (n := n.val) card
  have nd : ¬ p ∣ Nat.card (S ⧸ J) := hp.coprime_iff_not_dvd.mp
    (cop.of_dvd_left (by rw [card]; exact dvd_pow_self _ n.ne_zero))
  let w : Multiplicative F →* S := {
    toFun a := f (u a.toAdd)
    map_one' := by
      rw [show Multiplicative.toAdd 1 = (0 : F) from rfl, transvection_coeff_zero, map_one]
    map_mul' a b := by
      change f (u (a.toAdd + b.toAdd)) = _
      rw [transvection_add, map_mul] }
  let := MulAction.compHom (S ⧸ J) w
  obtain ⟨x, hx⟩ := pg.nonempty_fixed_point_of_prime_not_dvd_card (S ⧸ J) nd
  let K := (MulAction.stabilizer S x).comap f
  have upper (a : F) : u a ∈ K := MulAction.mem_fixedPoints.mp hx (Multiplicative.ofAdd a)
  refine Nat.card_le_card_of_injective (fun a : F => f (v a) • x) ?_
  intro a b eq
  change f (v a) • x = f (v b) • x at eq
  by_contra ne
  apply proper_stabilizer f cent hF J sol x
  apply eq_top_of_lower K upper (sub_ne_zero.mpr ne)
  change f (v (a - b)) • x = x
  rw [sub_eq_neg_add, transvection_add, ← transvection_inv, map_mul, map_inv,
    mul_smul, eq, inv_smul_smul]

end CatLib.SL2Section
