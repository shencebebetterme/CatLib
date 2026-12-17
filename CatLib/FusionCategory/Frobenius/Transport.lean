/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:27:52 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Transfer
public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.Equivalence
public import CatLib.FusionCategory.Frobenius.Statements
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Transporting Frobenius divisibility to arbitrary universes

The matrix Deligne product uses categories in `Type 1` with `Type`-valued
Hom spaces over ℂ. Finite-dimensionality and semisimplicity supply such
a model for every complex fusion category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts uliftCategory
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]

/-- Pull `D² / |X|²` back through a linear tensor equivalence. Both the
numerator and denominator are invariant. -/
theorem Divisibility.of_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Linear ℂ]
    (h : Divisibility D) : Divisibility C := by
  intro s X _ u
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := D)
  let := Fintype.ofFinite (SimpleClass D)
  let t := simpleDoubleDualIso (C := D) ℂ
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let Y := e.functor.obj X
  let := simple_obj e.functor X
  let v := (SimpleClass.repOfIso Y).symm ≪≫ t (SimpleClass.of Y) ≪≫
    (doubleDual D).mapIso (SimpleClass.repOfIso Y)
  rw [categoricalDimOfIso_equivalence ℂ s t e, ← squaredNormOfIso_map ℂ e.functor u v]
  exact h t Y v

/-- Finite lists of simple representatives parametrize the objects up to
isomorphism, and each Hom is equivalent to a finite power of ℂ. -/
theorem essentiallySmall (C : Type*) [Category* C] [FusionCategory ℂ C] :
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

/-- Transport the fusion structure to a linear tensor model in the universes
of CatLib's matrix Deligne product. -/
theorem exists_standard_model (C : Type*) [Category* C] [FusionCategory ℂ C] :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory ℂ D) (e : C ≌ D),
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
  let := FusionCategory.ofMonoidalEquivalence ℂ e.symm
  exact ⟨_, inferInstance, inferInstance, e, inferInstance, ⟨inferInstance⟩⟩

/-- It suffices to establish intrinsic divisibility in the universes of
CatLib's matrix Deligne product. -/
theorem divisibility_of_standard
    (h : ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E], Divisibility E)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C := by
  obtain ⟨D, c, f, e, lin, ⟨mon⟩⟩ := exists_standard_model C
  exact Divisibility.of_equivalence e (h _)

end CatLib.Frobenius
