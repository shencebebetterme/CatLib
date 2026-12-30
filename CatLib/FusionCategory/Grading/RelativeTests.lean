/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:23:44 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeComparison

/-!
# Moving past a homogeneous test object

Formula (24) of Gelaki–Naidu–Nikshych, before giving the test object
a relative central structure. We store the isomorphism in the direction
of Mathlib's half-braiding. Its restriction to a central generator is
the ordinary half-braiding after the canonical equivariance.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    {hf : γ.IsFaithful} [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
open CategoricalGroupAction Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace RelativeTranslation
variable (s : RelativeTranslation γ hf)
local notation "T" g:max => act R g
local notation "E" => EquivariantObject G R
local notation "U" => RelativeCenter.forget (ObjectProperty.ι (γ.component k C 1))

variable {g : G} {X X' : C} {Y Y' : RelativeCenter (γ.component k C 1).ι} {Z W : Center C}

def testOnImage (g : G) (X : C) (Z : Center C) :
    ((T g).obj ((J).obj Z)).1 ⊗ X ≅ X ⊗ Z.1 :=
  whiskerRightIso ((U).mapIso (s.u g Z)) X ≪≫ Z.2.β X

omit [Fact γ.NeutralNonzero] in
theorem testOnImage_natural (hx : γ.component k C g X) (p : (J).obj Z ⟶ (J).obj W) :
    ((T g).map p).f ▷ X ≫ (s.testOnImage g X W).hom =
      (s.testOnImage g X Z).hom ≫ X ◁ p.f := by
  have e := congrArg RelativeCenter.Hom.f (s.move g p)
  change ((T g).map p).f ≫ (s.u g W).hom.f = (s.u g Z).hom.f ≫ (γ.translatedCoefficient hf g p).f at e
  change _ ≫ (s.u g W).hom.f ▷ X ≫ (W.2.β X).hom =
    ((s.u g Z).hom.f ▷ X ≫ (Z.2.β X).hom) ≫ X ◁ p.f
  rw [← comp_whiskerRight_assoc, e, comp_whiskerRight, Category.assoc, Category.assoc,
    γ.translatedCoefficient_comm hf p hx]

/-- The family on all relative central objects, with a fixed test object. -/
def testIso (hx : γ.component k C g X) :
    (T g) ⋙ (U) ⋙ tensorRight X ≅ (U) ⋙ tensorLeft X :=
  (dense (γ := γ)).extendIso (F := (T g) ⋙ (U) ⋙ tensorRight X)
    (H := (U) ⋙ tensorLeft X) (s.testOnImage g X) (s.testOnImage_natural hx)

/-- The inverse of the crossing (24), in the ambient category. -/
def test (hx : γ.component k C g X) (Y : R) : ((T g).obj Y).1 ⊗ X ≅ X ⊗ Y.1 :=
  (s.testIso hx).app Y

@[reassoc] theorem test_natural (hx : γ.component k C g X) (p : Y ⟶ Y') :
    ((T g).map p).f ▷ X ≫ (s.test hx Y').hom = (s.test hx Y).hom ≫ X ◁ p.f :=
  (s.testIso hx).hom.naturality p

@[reassoc] theorem test_restrict (hx : γ.component k C g X) (Z : Center C) :
    (s.test hx ((J).obj Z)).hom = (s.u g Z).hom.f ▷ X ≫ (Z.2.β X).hom :=
  (dense (γ := γ)).extendIso_hom (F := (T g) ⋙ (U) ⋙ tensorRight X)
    (H := (U) ⋙ tensorLeft X) (s.testOnImage g X) (s.testOnImage_natural hx) Z

@[reassoc] theorem test_inclusion (hx : γ.component k C g X) (p : Y ⟶ (J).obj Z) :
    (s.test hx Y).hom ≫ X ◁ p.f =
      ((T g).map p ≫ (s.u g Z).hom).f ▷ X ≫ (Z.2.β X).hom := by
  rw [← s.test_natural, s.test_restrict, ← comp_whiskerRight_assoc]
  rfl

@[reassoc] theorem test_left (hx : γ.component k C g X) (hx' : γ.component k C g X')
    (f : X ⟶ X') (Y : R) :
    ((T g).obj Y).1 ◁ f ≫ (s.test hx' Y).hom = (s.test hx Y).hom ≫ f ▷ Y.1 := by
  obtain ⟨Z,⟨r⟩⟩ := γ.relativeRetracts Y
  apply (cancel_mono ((r.map ((U) ⋙ tensorLeft X')).i)).mp
  change (_ ≫ _) ≫ X' ◁ r.i.f = (_ ≫ _) ≫ X' ◁ r.i.f
  rw [Category.assoc, Category.assoc, s.test_inclusion, ← whisker_exchange, s.test_inclusion_assoc,
    whisker_exchange_assoc]
  erw [Z.2.naturality]
  rfl

/-- In degree one the test just recovers the original relative half-braiding. -/
theorem test_neutral (hx : (P) X) (Y : R) :
    (s.test hx Y).hom = ((oneIso G R).hom.app Y).f ▷ X ≫ (Y.2.β ⟨X,hx⟩).hom := by
  obtain ⟨Z,⟨r⟩⟩ := γ.relativeRetracts Y
  apply (cancel_mono ((r.map ((U) ⋙ tensorLeft X)).i)).mp
  change _ ≫ X ◁ r.i.f = (_ ≫ _) ≫ X ◁ r.i.f
  rw [s.test_inclusion, ← s.one, (oneIso G R).hom.naturality, Category.assoc]
  have h := r.i.comm ⟨X,hx⟩
  change r.i.f ▷ X ≫ (Z.2.β X).hom = _ at h
  erw [← h, ← comp_whiskerRight_assoc]
  rfl

end RelativeTranslation
end CatLib.FusionGrading
