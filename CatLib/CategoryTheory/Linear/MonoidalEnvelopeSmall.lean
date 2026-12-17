/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:33:56 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalEnvelope
public import CatLib.CategoryTheory.Linear.Transfer
public import CatLib.CategoryTheory.Monoidal.LinearDescent
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Adjunction.Limits

/-! # Monoidal extension to matrices with a locally small target

Restriction to singleton matrices recovers a given additive linear tensor
functor even if the target's Hom types live in a higher universe. Shrinking
only these Hom types allows direct use of the additive-envelope equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveEnvelope
open CategoryTheory CategoryTheory.Limits MonoidalCategory
universe u v
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type (u+1)} [Category.{u} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [HasFiniteBiproducts D] [LocallySmall.{u} D] (F : C ⥤ D)
    [F.Additive] [F.Linear k] [F.Monoidal]

/-- A monoidal linear functor extends to all finite sums, with a monoidal
comparison on singletons. -/
theorem exists_linear_monoidal_extension :
    ∃ (G : Mat_ C ⥤ D) (_ : G.Additive) (_ : G.Linear k) (_ : G.Monoidal)
        (i : Mat_.embedding C ⋙ G ≅ F), i.hom.IsMonoidal := by
  let E := ShrinkHoms.equivalence.{u} D
  let e := Monoidal.equivalenceTransported E
  let := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  let := e.fullyFaithfulInverse.additive_ofFullyFaithful
  let := linearOfFullyFaithful k e.inverse e.fullyFaithfulInverse
  let := linearFunctor_ofFullyFaithful k e.inverse e.fullyFaithfulInverse
  let : e.symm.functor.Additive := ‹e.inverse.Additive›
  let : e.functor.Additive := e.symm.inverse_additive
  let : e.symm.functor.Linear k := ‹e.inverse.Linear k›
  let : e.functor.Linear k := Equivalence.inverseLinear (R := k) e.symm
  let := monoidalPreadditiveOfEpiTensorators e.inverse
  let : HasFiniteProducts (Monoidal.Transported E) := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  let := HasFiniteBiproducts.of_hasFiniteProducts (C := Monoidal.Transported E)
  let K := F ⋙ e.functor
  let := liftMonoidal K
  let b := singletonLiftIso K
  let : b.hom.IsMonoidal := singletonLiftIso_monoidal K
  let G := Mat_.lift K ⋙ e.inverse
  let i := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight b e.inverse ≪≫
    Functor.associator F e.functor e.inverse ≪≫ Functor.isoWhiskerLeft F e.unitIso.symm ≪≫ F.rightUnitor
  exact ⟨G,inferInstance,inferInstance,inferInstance,i,
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight b.hom e.inverse ≫
      (Functor.associator F e.functor e.inverse).hom ≫ Functor.whiskerLeft F e.unitIso.inv ≫ F.rightUnitor.hom))⟩

end CatLib.AdditiveEnvelope
