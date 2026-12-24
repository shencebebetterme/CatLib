/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:35:47 +08:00
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Coherent composition of exact functors after derivation

A comparison `F ⋙ G ≅ P` induces a comparison `D(F) ⋙ D(G) ≅ D(P)`.
Localization preserves the associativity and unit diagrams of such
comparisons. This applies to a coherent group action and to the action
of the group on a forgetful functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.DerivedCoherence

open CategoryTheory Category Limits Localization DerivedCategory
open CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false

universe a b c d
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory.{a} A] [HasDerivedCategory.{b} B]
  [HasDerivedCategory.{c} C] [HasDerivedCategory.{d} D]

local notation "cpx" => ComplexShape.up ℤ

section
variable {U : A ⥤ A} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- Derive the unit constraint `U ≅ 𝟭 A`. -/
def unit (e : U ≅ 𝟭 A) : U.mapDerivedCategory ≅ 𝟭 (DerivedCategory A) :=
  liftNatIso Q (HomologicalComplex.quasiIso A cpx)
    (U.mapHomologicalComplex cpx ⋙ Q) Q _ _
    (isoWhiskerRight (NatIso.mapHomologicalComplex e cpx) Q)

/-- The unitor on a complex is obtained by applying `e` in every degree. -/
@[reassoc] theorem unit_app (e : U ≅ 𝟭 A) (X : CochainComplex A ℤ) :
    (unit e).hom.app (Q.obj X) =
      U.mapDerivedCategoryFactors.hom.app X ≫ Q.map ((e.hom.mapHomologicalComplex cpx).app X) := by
  simp [unit, Lifting.iso, NatIso.mapHomologicalComplex]

end

variable {F : A ⥤ B} {G : B ⥤ C} {P : A ⥤ C}
  [F.Additive] [G.Additive] [P.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]

/-- Derive a comparison `F ⋙ G ≅ P`, keeping the two derived functors separate. -/
def comp (e : F ⋙ G ≅ P) : F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ P.mapDerivedCategory :=
  liftNatIso Q (HomologicalComplex.quasiIso A cpx)
    (F.mapHomologicalComplex cpx ⋙ G.mapHomologicalComplex cpx ⋙ Q)
    (P.mapHomologicalComplex cpx ⋙ Q) _ _
    ((associator _ _ _).symm ≪≫ isoWhiskerRight (mapHomologicalComplexCompIso e cpx) Q)

instance comp_commShift (e : F ⋙ G ≅ P) :
    NatTrans.CommShift (comp e).hom ℤ := by
  unfold comp
  apply +allowSynthFailures NatTrans.CommShift.liftNatTrans
  dsimp
  infer_instance

/-- The comparison on a complex, expressed through the localization
isomorphisms and the componentwise comparison. -/
@[reassoc] theorem comp_app (e : F ⋙ G ≅ P) (X : CochainComplex A ℤ) :
    (comp e).hom.app (Q.obj X) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app X) ≫
      G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex cpx).obj X) ≫
      Q.map ((e.hom.mapHomologicalComplex cpx).app X) ≫
        P.mapDerivedCategoryFactors.inv.app X := by
  simp [comp, Lifting.iso, mapHomologicalComplexCompIso, NatIso.mapHomologicalComplex]

variable {H : C ⥤ D} {R : B ⥤ D} {S : A ⥤ D}
  [H.Additive] [R.Additive] [S.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]

set_option maxHeartbeats 800000 in
/-- Equality of the two composites from three exact functors to `S`
is preserved by passage to derived categories. -/
theorem assoc (e : F ⋙ G ≅ P) (f : G ⋙ H ≅ R) (g : P ⋙ H ≅ S) (h : F ⋙ R ≅ S)
    (w : ∀ X, H.map (e.hom.app X) ≫ g.hom.app X =
      f.hom.app (F.obj X) ≫ h.hom.app X) (X : DerivedCategory A) :
    H.mapDerivedCategory.map ((comp e).hom.app X) ≫ (comp g).hom.app X =
      (comp f).hom.app (F.mapDerivedCategory.obj X) ≫ (comp h).hom.app X := by
  suffices whiskerRight (comp e).hom H.mapDerivedCategory ≫ (comp g).hom =
      (associator _ _ _).hom ≫ whiskerLeft F.mapDerivedCategory (comp f).hom ≫
        (comp h).hom by
    simpa using NatTrans.congr_app this X
  apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso A cpx)
  intro K
  have hk : (H.mapHomologicalComplex cpx).map ((e.hom.mapHomologicalComplex cpx).app K) ≫
      (g.hom.mapHomologicalComplex cpx).app K =
      (f.hom.mapHomologicalComplex cpx).app ((F.mapHomologicalComplex cpx).obj K) ≫
        (h.hom.mapHomologicalComplex cpx).app K := by
    ext n
    exact w (K.X n)
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, associator_hom_app,
    id_comp, comp_app e, comp_app g, comp_app h, Functor.map_comp, Category.assoc]
  rw [← H.mapDerivedCategory.map_comp_assoc (P.mapDerivedCategoryFactors.inv.app K), Iso.inv_hom_id_app, H.mapDerivedCategory.map_id,
    id_comp, mapDerivedCategoryFactors_hom_naturality_assoc,
    ← Q.map_comp_assoc, hk, Q.map_comp_assoc]
  erw [← (comp f).hom.naturality_assoc, comp_app f]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Functor.comp_map]

section
variable {U : B ⥤ B} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- Derivation respects the constraint `U(F(X)) ≅ F(X)`. -/
theorem unit_left (e : U ≅ 𝟭 B) (f : F ⋙ U ≅ F)
    (w : ∀ X, f.hom.app X = e.hom.app (F.obj X)) (X : DerivedCategory A) :
    (comp f).hom.app X = (unit e).hom.app (F.mapDerivedCategory.obj X) := by
  suffices (comp f).hom = whiskerLeft F.mapDerivedCategory (unit e).hom by
    exact NatTrans.congr_app this X
  apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso A cpx)
  intro K
  have hk : (f.hom.mapHomologicalComplex cpx).app K =
      (e.hom.mapHomologicalComplex cpx).app ((F.mapHomologicalComplex cpx).obj K) := by
    ext n
    exact w (K.X n)
  rw [comp_app, hk, whiskerLeft_app, ← unit_app_assoc]
  erw [(unit e).hom.naturality_assoc]
  simp

end
section
variable {U : A ⥤ A} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- Derivation respects the constraint `F(U(X)) ≅ F(X)`. -/
theorem unit_right (e : U ≅ 𝟭 A) (f : U ⋙ F ≅ F)
    (w : ∀ X, f.hom.app X = F.map (e.hom.app X)) (X : DerivedCategory A) :
    (comp f).hom.app X = F.mapDerivedCategory.map ((unit e).hom.app X) := by
  suffices (comp f).hom = whiskerRight (unit e).hom F.mapDerivedCategory by
    exact NatTrans.congr_app this X
  apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso A cpx)
  intro K
  have hk : (f.hom.mapHomologicalComplex cpx).app K =
      (F.mapHomologicalComplex cpx).map ((e.hom.mapHomologicalComplex cpx).app K) := by
    ext n
    exact w (K.X n)
  rw [comp_app, hk, whiskerRight_app, unit_app, Functor.map_comp,
    ← mapDerivedCategoryFactors_hom_naturality_assoc]
  erw [F.mapDerivedCategoryFactors.hom_inv_id_app K, Category.comp_id]

end
end CatLib.DerivedCoherence
