/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:10:59 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicAction
public import CatLib.FusionCategory.Pointed.Braided.IntrinsicForm

/-! # Symmetries on pointed categories of odd cyclic order

In a symmetric pointed category the quadratic form is a character
fixed by inversion. Thus it is trivial on the odd part. In the cyclic
case the self-crossing of a generator determines the whole braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (k : Type*) [Field k] [IsAlgClosed k] {D : Type*} [Category* D]
    [PointedFusionCategory k D]

theorem self_of_odd [SymmetricCategory D] (x : (Skeleton D)ˣ)
    (odd : Odd (orderOf x)) : (β_ (rep x) (rep x)).hom = 𝟙 _ := by
  let := finiteUnits k D
  let Q := fusionForm k D
  have mul (a b : (Skeleton D)ˣ) : Q.q (a*b) = Q.q a * Q.q b :=
    div_eq_one.mp ((centralizes_rep_iff k D a b).mp (SymmetricCategory.symmetry _ _))
  let χ := MonoidHom.mk' Q.q mul
  have inv : χ x⁻¹ = χ x := Q.inv x
  rw [map_inv] at inv
  have two : χ x ^ 2 = 1 := by rw [sq,← inv_mul_cancel (χ x),inv]
  have one : χ x = 1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes odd.coprime_two_right
      (orderOf_dvd_of_pow_eq_one (by rw [← map_pow,pow_orderOf_eq_one,map_one]))
      (orderOf_dvd_of_pow_eq_one two))
  change Q.q x = 1 at one
  rw [self_fusionForm k D x,show (fusionForm k D).q x = 1 from one,Units.val_one,one_smul]

theorem symmetry_unique [IsCyclic (Skeleton D)ˣ] (odd : Odd (Nat.card (Skeleton D)ˣ))
    (b c : SymmetricCategory D) : b.toBraidedCategory = c.toBraidedCategory := by
  let := finiteUnits k D
  obtain ⟨x,gen⟩ := IsCyclic.exists_generator (α := (Skeleton D)ˣ)
  have cover := (units_groupOfSimples k D).cover_of_generator gen
  have ox := Odd.of_dvd_nat odd (orderOf_dvd_natCard x)
  refine braiding_ext_of_levels (k := k) cover _ _ ?_
  exact (@self_of_odd k _ _ D _ _ b x ox).trans (@self_of_odd k _ _ D _ _ c x ox).symm

end CatLib.PointedBraiding
