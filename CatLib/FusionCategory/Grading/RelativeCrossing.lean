/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:32:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeDegrees
public import CatLib.CategoryTheory.Monoidal.RelativeCentralLift

/-!
# The crossed braiding as an isomorphism in the relative center

If the homogeneous test object itself has a relative half-braiding,
the exchange is a relative central morphism. To see this, embed the
second object in the restriction of a central object, use the central
lift of restriction, and project back. This proves the intertwining
condition in Gelaki–Naidu–Nikshych, diagram (25).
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
local notation "b" => RelativeCenter.exchange (ObjectProperty.ι (γ.component k C 1))
variable {g h : G} {X Y Z X' Y' : RelativeCenter (γ.component k C 1).ι}
    {V W : Center C}

/-- The crossing preserves the relative central structures. -/
theorem test_comm (hx : γ.component k C g X.1) (Y : R) (A : γ.Component 1) :
    (s.test hx Y).hom ▷ A.obj ≫ ((X ⊗ Y).2.β A).hom =
      ((((T g).obj Y ⊗ X).2.β A)).hom ≫ A.obj ◁ (s.test hx Y).hom := by
  obtain ⟨V,⟨r⟩⟩ := γ.relativeRetracts Y
  let f : (T g).obj Y ⊗ X ⟶ X ⊗ Y :=
    ((T g).map r.i ≫ (s.u g V).hom) ▷ X ≫
    (RelativeCenter.centralIso (P).ι V X).hom ≫ X ◁ r.r
  have eq : (s.test hx Y).hom = f.f := by
    change _ = _ ▷ X.1 ≫ (V.2.β X.1).hom ≫ X.1 ◁ r.r.f
    rw [← s.test_inclusion_assoc hx r.i, ← whiskerLeft_comp]
    have e : r.i.f ≫ r.r.f = 𝟙 _ := congrArg RelativeCenter.Hom.f r.retract
    rw [e, whiskerLeft_id, Category.comp_id]
  rw [eq]
  exact f.comm A

/-- The canonical crossed exchange with a homogeneous first object. -/
def cross (hx : γ.component k C g X.1) (Y : R) : X ⊗ Y ≅ (T g).obj Y ⊗ X :=
  (RelativeCenter.isoMk (X := (T g).obj Y ⊗ X) (Y := X ⊗ Y) (s.test hx Y)
    (s.test_comm (X := X) hx Y)).symm

@[reassoc] theorem cross_left (hx : γ.component k C g X.1) (hx' : γ.component k C g X'.1)
    (f : X ⟶ X') (Y : R) :
    f ▷ Y ≫ (s.cross hx' Y).hom = (s.cross hx Y).hom ≫ (T g).obj Y ◁ f := by
  apply (cancel_epi (s.cross hx Y).inv).mp
  apply (cancel_mono (s.cross hx' Y).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact RelativeCenter.Hom.ext (s.test_left hx hx' f.f Y).symm

@[reassoc] theorem cross_right (hx : γ.component k C g X.1) (p : Y ⟶ Y') :
    X ◁ p ≫ (s.cross hx Y').hom = (s.cross hx Y).hom ≫ (T g).map p ▷ X := by
  apply (cancel_epi (s.cross hx Y).inv).mp
  apply (cancel_mono (s.cross hx Y').inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact RelativeCenter.Hom.ext (s.test_natural hx p).symm

/-- Testing against any map to a restricted object identifies the
crossed braiding with the original central exchange. -/
@[reassoc] theorem cross_map (hx : γ.component k C g X.1) (p : Y ⟶ (J).obj V) :
    (s.cross hx Y).hom ≫ ((T g).map p ≫ (s.u g V).hom) ▷ X =
      X ◁ p ≫ (b X V).hom := by
  apply (cancel_epi (s.cross hx Y).inv).mp
  apply (cancel_mono (b X V).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact RelativeCenter.Hom.ext (s.test_inclusion hx p).symm

@[reassoc] theorem cross_restrict (hx : γ.component k C g X.1) (V : Center C) :
    (s.cross hx ((J).obj V)).hom ≫ (s.u g V).hom ▷ X = (b X V).hom := by
  simpa using s.cross_map (X := X) hx (𝟙 ((J).obj V))

end RelativeTranslation
end CatLib.FusionGrading
