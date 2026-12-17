/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:04:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Transport

/-! # A multifusion model with small morphism spaces -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Linking
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts uliftCategory
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MultifusionCategory k D]
    (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k] [e.functor.Monoidal]

@[instance_reducible] def ofMonoidalEquivalence : MultifusionCategory k C := by
  letI : HasFiniteProducts C := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  letI := abelianOfEquivalence e.functor
  letI := rigidCategoryOfEquivalence e.toAdjunction
  letI := monoidalPreadditive_of_faithful e.functor
  have ss := isFiniteSemisimple_of_equivalence e (IsMultifusionCategory.semisimple (k := k) (C := D))
  letI : Finite (SimpleClass D) := FiniteAbelianCategory.finite_simples (k := k)
  letI : Finite (SimpleClass C) := Finite.of_equiv (SimpleClass D) (SimpleClass.equivOfEquivalence e).symm
  letI : LocallyFinite k C :=
    { hom_finite := fun X Y => FiniteDimensional.of_injective
        (e.functor.mapLinearMap k) e.functor.map_injective
      finite_length := fun X => (ss X).hasFiniteLength }
  letI : MonoidalLinear k C := MonoidalLinear.ofFaithful k e.functor
  letI : IsMultitensorCategory k C := {}
  letI := IsMultifusionCategory.ofSemisimple k C ss
  exact MultifusionCategory.ofExisting k C
end

/-- Finite lists of simple representatives parametrize the objects up to
isomorphism, and each Hom is equivalent to a finite power of ℂ. -/
theorem essentiallySmall (C : Type*) [Category* C] [MultifusionCategory ℂ C] :
    EssentiallySmall.{0} C := by
  classical
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let obj (a : Σ n : ℕ, Fin n → SimpleClass C) : Skeleton C :=
    toSkeleton (⨁ fun j => (a.2 j).rep)
  refine (essentiallySmall_iff C).mpr ⟨small_of_surjective (f := obj) ?_,
    ⟨fun x y => ⟨_, ⟨(Module.finBasis ℂ (x ⟶ y)).equivFun.toEquiv⟩⟩⟩⟩
  intro X
  obtain ⟨n, V, ⟨iso⟩⟩ :=
    (IsMultifusionCategory.semisimple (k := ℂ) ((fromSkeleton C).obj X)).exists_rep_decomposition
  exact ⟨⟨n, V⟩, toSkeleton_eq_iff.mpr ⟨iso.symm⟩⟩

/-- Transport the multifusion structure to a linear tensor model in the universes
of CatLib's matrix Deligne product. -/
theorem exists_standard_model (C : Type*) [Category* C] [MultifusionCategory ℂ C] :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : MultifusionCategory ℂ D) (e : C ≌ D),
      e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal := by
  let := essentiallySmall C
  let E : C ≌ ULift.{1} (SmallModel.{0} C) := (equivSmallModel C).trans ULift.equivalence
  let e := Monoidal.equivalenceTransported E
  let := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  let := e.fullyFaithfulInverse.additive_ofFullyFaithful
  let := linearOfFullyFaithful ℂ e.inverse e.fullyFaithfulInverse
  let := linearFunctor_ofFullyFaithful ℂ e.inverse e.fullyFaithfulInverse
  let : e.symm.functor.Additive := ‹e.inverse.Additive›
  let : e.symm.functor.Linear ℂ := ‹e.inverse.Linear ℂ›
  let : e.functor.Linear ℂ := Equivalence.inverseLinear (R := ℂ) e.symm
  let : e.symm.functor.Monoidal := inferInstanceAs e.inverse.Monoidal
  let := ofMonoidalEquivalence ℂ e.symm
  exact ⟨_, inferInstance, inferInstance, e, inferInstance, ⟨inferInstance⟩⟩

end CatLib.Frobenius.Linking
