/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:42:08 +08:00
-/
module

public import CatLib.CategoryTheory.DerivedCoherence
public import CatLib.CategoryTheory.DerivedSeparation
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! # Deriving a coproduct presentation of an adjunction monad

For an exact adjunction `I ⊣ U` and isomorphisms `U ⋙ F j ≅ U`,
suppose the translates of the unit present `U (I X)` as a finite
coproduct of `F j X`. The derived adjunction has the same presentation.
We check this in each degree, then transport across the localization
comparisons for the functors and the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.DerivedCoherence

open CategoryTheory Category Limits DerivedCategory FunctorSeparation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe a b
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{a} A] [HasDerivedCategory.{b} B]
  {I : A ⥤ B} {U : B ⥤ A}
  [I.Additive] [U.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] (adj : I ⊣ U)

local notation "cpx" => ComplexShape.up ℤ

/-- Formula for the derived unit on a cochain complex, in terms of the
localization comparisons. -/
theorem adjunction_unit_app (K : CochainComplex A ℤ) :
    (derivedAdjunction adj).unit.app (Q.obj K) =
      Q.map ((adj.unit.mapHomologicalComplex cpx).app K) ≫
      U.mapDerivedCategoryFactors.inv.app ((I.mapHomologicalComplex cpx).obj K) ≫
      U.mapDerivedCategory.map (I.mapDerivedCategoryFactors.inv.app K) := by
  let : CatCommSq (I.mapHomologicalComplex cpx) Q Q I.mapDerivedCategory :=
    ⟨I.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (U.mapHomologicalComplex cpx) Q Q U.mapDerivedCategory :=
    ⟨U.mapDerivedCategoryFactors.symm⟩
  exact (complexAdjunction adj cpx).localization_unit_app Q
    (HomologicalComplex.quasiIso A cpx) Q (HomologicalComplex.quasiIso B cpx)
    I.mapDerivedCategory U.mapDerivedCategory K

section
variable {T : A ⥤ A} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (u : U ⋙ T ≅ U)

/-- The natural map `D(T) X ⟶ D(U) D(I) X` obtained by translating
the unit with an isomorphism `U ⋙ T ≅ U`. -/
def leg : T.mapDerivedCategory ⟶ I.mapDerivedCategory ⋙ U.mapDerivedCategory where
  app X := T.mapDerivedCategory.map ((derivedAdjunction adj).unit.app X) ≫
    (comp u).hom.app (I.mapDerivedCategory.obj X)
  naturality X Y f := by
    have h := (derivedAdjunction adj).unit.naturality f
    simp only [Functor.id_map] at h
    rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (T.mapDerivedCategory.map ((derivedAdjunction adj).unit.app X) ≫ ·)
      ((comp u).hom.naturality (I.mapDerivedCategory.map f))

/-- The translate on complexes has component
`T.map (adj.unit.app (K.X n)) ≫ u.hom.app (I.obj (K.X n))`. -/
def complexLeg (K : CochainComplex A ℤ) :
    (T.mapHomologicalComplex cpx).obj K ⟶
      (U.mapHomologicalComplex cpx).obj ((I.mapHomologicalComplex cpx).obj K) :=
  (T.mapHomologicalComplex cpx).map ((adj.unit.mapHomologicalComplex cpx).app K) ≫
    (u.hom.mapHomologicalComplex cpx).app ((I.mapHomologicalComplex cpx).obj K)

/-- The localization square for the translated unit. -/
theorem leg_app (K : CochainComplex A ℤ) :
    (leg adj u).app (Q.obj K) ≫
        U.mapDerivedCategory.map (I.mapDerivedCategoryFactors.hom.app K) ≫
        U.mapDerivedCategoryFactors.hom.app ((I.mapHomologicalComplex cpx).obj K) =
      T.mapDerivedCategoryFactors.hom.app K ≫ Q.map (complexLeg adj u K) := by
  dsimp only [leg]
  rw [Category.assoc]
  erw [← (comp u).hom.naturality_assoc (I.mapDerivedCategoryFactors.hom.app K), comp_app]
  simp only [adjunction_unit_app, Functor.map_comp, Functor.comp_map, Category.assoc,
    Iso.inv_hom_id_app, Functor.comp_obj, comp_id]
  rw [← T.mapDerivedCategory.map_comp_assoc
      (U.mapDerivedCategory.map (I.mapDerivedCategoryFactors.inv.app K)),
    ← U.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, U.mapDerivedCategory.map_id,
    T.mapDerivedCategory.map_id, id_comp,
    ← T.mapDerivedCategory.map_comp_assoc (U.mapDerivedCategoryFactors.inv.app _), Iso.inv_hom_id_app, T.mapDerivedCategory.map_id,
    id_comp]
  erw [CategoryTheory.Functor.mapDerivedCategoryFactors_hom_naturality_assoc,
    complexLeg, Q.map_comp]
  rfl

end

section
variable {J : Type*} {D : Type*} [Category* D] {Z Z' : J → D}

/-- Transport a coproduct presentation by isomorphisms on the legs
and on the common target, with commuting squares `i j ≫ v = u j ≫ i' j`. -/
def transportCofan (c : Cofan Z) (d : Cofan Z') (u : ∀ j, Z j ≅ Z' j) (v : c.pt ≅ d.pt)
    (h : ∀ j, c.inj j ≫ v.hom = (u j).hom ≫ d.inj j) (hd : IsColimit d) : IsColimit c :=
  (IsColimit.equivOfNatIsoOfIso (Discrete.natIso (fun j => u j.as)) c d
    (Cocone.ext v (fun j => by
      change ((u j.as).inv ≫ c.inj j.as) ≫ v.hom = d.inj j.as
      rw [Category.assoc, h, Iso.inv_hom_id_assoc]))).symm hd

end

variable {J : Type*} (F : J → A ⥤ A) [∀ j, (F j).Additive]
    [∀ j, PreservesFiniteLimits (F j)] [∀ j, PreservesFiniteColimits (F j)]
    (u : ∀ j, U ⋙ F j ≅ U)

/-- The cocone formed by the translates of the unit on complexes. -/
def complexCofan (K : CochainComplex A ℤ) :
    Cofan (fun j => ((F j).mapHomologicalComplex cpx).obj K) :=
  Cofan.mk _ (fun j => complexLeg adj (u j) K)

/-- The same cocone on the derived category. -/
def derivedCofan (X : DerivedCategory A) :
    Cofan (fun j => (F j).mapDerivedCategory.obj X) :=
  Cofan.mk _ (fun j => (leg adj (u j)).app X)

variable (hc : ∀ X : A, IsColimit (Cofan.mk (U.obj (I.obj X))
    (f := fun j => (F j).obj X)
    (fun j => (F j).map (adj.unit.app X) ≫ (u j).hom.app (I.obj X))))

/-- If the original cocone is a coproduct on every object, the
componentwise cocone on complexes is a coproduct as well. -/
def complexCofanColimit (K : CochainComplex A ℤ) : IsColimit (complexCofan adj F u K) :=
  HomologicalComplex.isColimitOfEval _ _ (fun n =>
    (Cofan.isColimitMapCoconeEquiv (HomologicalComplex.eval A cpx n) _
      (complexCofan adj F u K)).symm (hc (K.X n)))

/-- A finite coproduct presentation of the adjunction monad by translates
of its unit passes to the derived adjunction. -/
def derivedCofanColimit [Finite J] (X : DerivedCategory A) : IsColimit (derivedCofan adj F u X) := by
  let K := Q.objPreimage X
  let e : X ≅ Q.obj K := (Q.objObjPreimageIso X).symm
  let t := complexCofan adj F u K
  let s := Cofan.mk (Q.obj t.pt) (f := fun j => Q.obj (((F j).mapHomologicalComplex cpx).obj K))
    (fun j => Q.map (t.inj j))
  have hs : IsColimit s :=
    (Cofan.isColimitMapCoconeEquiv Q _ t) (isColimitOfPreserves Q (complexCofanColimit adj F u hc K))
  let v : (derivedCofan adj F u X).pt ≅ s.pt :=
    (I.mapDerivedCategory ⋙ U.mapDerivedCategory).mapIso e ≪≫
      U.mapDerivedCategory.mapIso (I.mapDerivedCategoryFactors.app K) ≪≫
      U.mapDerivedCategoryFactors.app ((I.mapHomologicalComplex cpx).obj K)
  refine transportCofan _ s (fun j => (F j).mapDerivedCategory.mapIso e ≪≫
    (F j).mapDerivedCategoryFactors.app K) v (fun j => ?_) hs
  change (leg adj (u j)).app X ≫ (I.mapDerivedCategory ⋙ U.mapDerivedCategory).map e.hom ≫
    U.mapDerivedCategory.map (I.mapDerivedCategoryFactors.hom.app K) ≫
    U.mapDerivedCategoryFactors.hom.app _ =
    ((F j).mapDerivedCategory.map e.hom ≫ (F j).mapDerivedCategoryFactors.hom.app K) ≫
      Q.map (complexLeg adj (u j) K)
  rw [← (leg adj (u j)).naturality_assoc, leg_app, Category.assoc]

end CatLib.DerivedCoherence
