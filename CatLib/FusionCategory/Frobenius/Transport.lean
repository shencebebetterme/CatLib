/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:27:52 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.Resize
public import CatLib.FusionCategory.Frobenius.Statements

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
    EssentiallySmall.{0} C :=
  MultifusionCategory.essentiallySmall ℂ C

/-- Transport the fusion structure to a linear tensor model in the universes
of CatLib's matrix Deligne product. -/
theorem exists_standard_model (C : Type*) [Category* C] [FusionCategory ℂ C] :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory ℂ D) (e : C ≌ D),
      e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal :=
  FusionCategory.exists_standard_model ℂ C

/-- It suffices to establish intrinsic divisibility in the universes of
CatLib's matrix Deligne product. -/
theorem divisibility_of_standard
    (h : ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E], Divisibility E)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C := by
  obtain ⟨D, c, f, e, lin, ⟨mon⟩⟩ := exists_standard_model C
  exact Divisibility.of_equivalence e (h _)

end CatLib.Frobenius
