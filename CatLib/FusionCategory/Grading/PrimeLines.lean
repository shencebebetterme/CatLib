/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:02:18 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralPointed
public import CatLib.FusionCategory.Grading.CategoricalBurnside
public import CatLib.FusionCategory.Grading.SolvableInvertible
public import CatLib.FusionCategory.Pointed.InvertibleLabels
public import CatLib.FusionCategory.Symmetric.DeligneConsequences

/-! # Detecting a central Tannakian subcategory from prime-order lines

In a solvable category with trivial universal grading, the central
invertibles inject into the invertibles. If the latter have prime order,
this is a bijection. When the total dimension has at most two prime
factors, the centralizer of the central lines again has an invertible
object distinct from the unit. Hence these lines centralize each other.
Odd order then implies that they are Tannakian.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 4096

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- A tensor functor reflecting the unit must biject the invertibles
when the source has a nontrivial line and the target has a prime
number of invertible classes. -/
theorem bijective_units_of_prime (F : C ⥤ D) [F.Monoidal]
    (prime : (Nat.card (Skeleton D)ˣ).Prime)
    (reflects : ∀ X, (F.obj X ≅ 𝟙_ D) → Nonempty (X ≅ 𝟙_ C))
    (witness : ∃ X : C, IsTensorInvertible X ∧ ¬ Nonempty (X ≅ 𝟙_ C)) :
    Function.Bijective (Units.map (Skeleton.monoidHom F)) := by
  let := Nat.finite_of_card_ne_zero prime.ne_zero
  let f := Units.map (Skeleton.monoidHom F)
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro a h
    let X := (fromSkeleton C).obj a.val
    have eq : toSkeleton (F.obj X) = (1 : Skeleton D) := congrArg Units.val h
    rw [Skeleton.one_eq,toSkeleton_eq_toSkeleton_iff] at eq
    have u := toSkeleton_eq_toSkeleton_iff.mpr (reflects X eq.some)
    exact Units.ext ((toSkeleton_fromSkeleton_obj a.val).symm.trans u)
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨inj,?_⟩
  rcases prime.eq_one_or_self_of_dvd _ (Subgroup.card_dvd_of_injective f inj) with h | h
  · obtain ⟨X,hX,ne⟩ := witness
    let := (Nat.card_eq_one_iff_unique.mp h).1
    have e := Subsingleton.elim ((isTensorInvertible_iff_isUnit X).mp hX).unit 1
    exact (ne (toSkeleton_eq_toSkeleton_iff.mp (congrArg Units.val e))).elim
  · exact h

end

section
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]

omit [Fintype (SimpleClass C)] in
/-- In prime order, a fusion subcategory containing even one nontrivial
line contains the whole pointed subcategory. -/
theorem ClosedSimpleClasses.invertibles_le_of_prime (S : ClosedSimpleClasses k C)
    (prime : (Nat.card (Skeleton C)ˣ).Prime)
    (witness : ∃ X : S.Category, IsTensorInvertible X ∧ ¬ Nonempty (X ≅ 𝟙_ S.Category)) :
    invertibles k C ≤ S := by
  let F := S.property.ι
  have bij := bijective_units_of_prime F prime
    (fun _ e => ⟨F.preimageIso (e ≪≫ Functor.Monoidal.εIso F)⟩) witness
  intro i hi
  let a := ((isTensorInvertible_iff_isUnit i.rep).mp hi).unit
  obtain ⟨x,hx⟩ := bij.surjective a
  let Y := (fromSkeleton S.Category).obj x.val
  have e : toSkeleton (F.obj Y) = toSkeleton i.rep := congrArg Units.val hx
  exact (S.simple_rep i).mp (S.property.prop_of_iso (toSkeleton_eq_toSkeleton_iff.mp e).some
    Y.property)

variable [CharZero k] {n : ℕ} {t : FusionTable n} (a : t.DiagonalSupport)
    {e : Fin n ≃ SimpleClass C} (h : categoryTable k e = t)
include a h

/-- Forgetting half-braidings is bijective on lines in the solvable,
diagonally supported case of prime order invertibles. -/
theorem FusionTable.DiagonalSupport.bijective_central_lines
    (prime : (Nat.card (Skeleton C)ˣ).Prime) (sol : IsSolvableFusion k C)
    (nt : fusionGlobalFPDim (C := C) k ≠ 1) :
    Function.Bijective (Units.map (Skeleton.monoidHom (Center.forget C))) :=
  bijective_units_of_prime (Center.forget C) prime (a.unit_lift h) (sol.exists_central_invertible nt)

end

namespace FusionTable.DiagonalSupport
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
    {n : ℕ} {t : FusionTable n} (a : t.DiagonalSupport)
    {e : Fin n ≃ SimpleClass C} (h : categoryTable k e = t)
local notation "Z" => invertibles k (Center C)

include a h in
/-- For dimension supported on two primes, an odd prime number of
invertible objects lifts to a Tannakian subcategory of the center. -/
theorem central_tannakian_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (odd : Odd p)
    (units : Nat.card (Skeleton C)ˣ = p) {r s : ℕ}
    (dim : fusionGlobalFPDim (C := C) k = ↑(p ^ (r+1) * q ^ s)) :
    (Z).fpDim = p ∧ (Z).Tannakian := by
  have nt : fusionGlobalFPDim (C := C) k ≠ 1 := by
    rw [dim,ne_eq,Nat.cast_eq_one]
    intro eq
    apply hp.not_dvd_one
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _
  have bij := a.bijective_central_lines h (units.symm ▸ hp)
    (solvable_of_two_prime_dimension hp hq dim) nt
  have order : Nat.card (Skeleton (Center C))ˣ = p :=
    (Nat.card_congr (Equiv.ofBijective _ bij)).trans units
  have mass : (Z).fpDim = (p : ℝ) := by
    rw [ClosedSimpleClasses.fpDim_invertibles,order]
  have prod := (Z).fpDim_mul_centralizer_of_ambient_nondegenerate
    (isMugerNondegenerate_center k)
  rw [mass,globalFPDim_center,dim] at prod
  have central : (Z).centralizer.fpDim = ↑(p ^ (r+r+1) * q ^ (s+s)) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hp.ne_zero)
    rw [prod]
    push_cast
    simp only [pow_succ,pow_add]
    ring
  have many := exists_nontrivial_invertible_of_two_prime_dimension
    (C := (Z).centralizer.Category) (k := k) hp hq (a := r+r+1) (b := s+s)
    (by omega) central
  have sym := (Z).centralizer.invertibles_le_of_prime (order.symm ▸ hp) many
  let := (Z).inheritedSymmetry sym
  exact ⟨mass,((Z).tannakian_iff sym).mpr
    (isTannakian_of_odd_fpDim_over k (C := (Z).Category) mass odd)⟩

end FusionTable.DiagonalSupport
end CatLib
