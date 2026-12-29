/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The comparison square follows quantum-topology 4934c65,
TensorCat/Picard/LiftedExtension.lean, using CatLib module equivalences.
-/
module

public import CatLib.FusionCategory.Grading.BraidedCrossedExtension

/-! # Equivalences of lifted crossed extensions

The isomorphism of markings must preserve their identifications of the
neutral action. Composition uses the composite lineator. Inversion uses
the module unit, which is itself compatible with the lineators.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding.LiftComparison
open CategoryTheory MonoidalCategory CategoricalGroupAction BraidedAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {k G C D U V : Type*} [Field k] [Group G]
    [Category* C] [BraidedFusionCategory k C]
    [Category* D] [FusionCategory k D] [CategoricalGroupAction G D] [TensorGroupAction k G D]
    [Category* U] [FusionCategory k U] [CategoricalGroupAction G U] [TensorGroupAction k G U]
    [Category* V] [FusionCategory k V] [CategoricalGroupAction G V] [TensorGroupAction k G V]
    {F : C ⥤ D} [F.Monoidal] {H : C ⥤ U} [H.Monoidal] {K : C ⥤ V} [K.Monoidal]
    {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]
local notation "A" g:max => Functor.obj (BraidedAut.action L) (Discrete.mk g)
local notation "t" J:max g:max => lineatorIso (ModuleFunctor.toFunctor J) g

/-- A change of marking is compatible with both action identifications. -/
def Preserves (x : LiftComparison F L) (y : LiftComparison H L)
    (J : ModuleFunctor (Discrete G) D U) (i : F ⋙ J.toFunctor ≅ H) : Prop :=
  ∀ (g : G) (X : C),
    (t J g).hom.app (F.obj X) ≫ J.toFunctor.map ((x.iso g).hom.app X) ≫
        i.hom.app ((A g).obj X) =
      (act U g).map (i.hom.app X) ≫ (y.iso g).hom.app X

variable {x : LiftComparison F L} {y : LiftComparison H L} {z : LiftComparison K L}

theorem preserves_id (x : LiftComparison F L) :
    x.Preserves x (ModuleFunctor.id _ D) (Functor.rightUnitor F) := by
  intro g X
  change 𝟙 _ ≫ (x.iso g).hom.app X ≫ 𝟙 _ = (act D g).map (𝟙 _) ≫ _
  rw [(act D g).map_id,Category.comp_id]
  rfl

theorem Preserves.trans {J : ModuleFunctor (Discrete G) D U} {R : ModuleFunctor (Discrete G) U V}
    {i : F ⋙ J.toFunctor ≅ H} {j : H ⋙ R.toFunctor ≅ K}
    (a : x.Preserves y J i) (b : y.Preserves z R j) :
    x.Preserves z (J.comp R) ((Functor.associator F J.toFunctor R.toFunctor).symm ≪≫
      Functor.isoWhiskerRight i R.toFunctor ≪≫ j) := by
  intro g X
  let f := R.toFunctor
  change ((t R g).hom.app (J.toFunctor.obj (F.obj X)) ≫ f.map ((t J g).hom.app (F.obj X))) ≫
      f.map (J.toFunctor.map ((x.iso g).hom.app X)) ≫
        𝟙 _ ≫ f.map (i.hom.app ((A g).obj X)) ≫ j.hom.app ((A g).obj X) =
    (act V g).map (𝟙 _ ≫ f.map (i.hom.app X) ≫ j.hom.app X) ≫ _
  rw [Category.id_comp,Category.id_comp,Category.assoc,← f.map_comp_assoc,
    ← f.map_comp_assoc,Category.assoc,a,f.map_comp,Category.assoc]
  erw [← (t R g).hom.naturality_assoc (i.hom.app X),b,(act V g).map_comp,Category.assoc]
  rfl

variable (J : ModuleEquivalence (Discrete G) D U)
local notation "j₀" => J.toFunctor
local notation "r₀" => J.inverse.toFunctor
local notation "e₀" => J.toFunctor.asEquivalence

def inverseMarking (i : F ⋙ (j₀) ≅ H) : H ⋙ (r₀) ≅ F :=
  Functor.isoWhiskerRight i.symm (r₀) ≪≫ Functor.associator F (j₀) (r₀) ≪≫
    Functor.isoWhiskerLeft F (e₀).unitIso.symm ≪≫ Functor.rightUnitor F

omit [TensorGroupAction k G D] [TensorGroupAction k G U] [FusionCategory k D] [FusionCategory k U] in
theorem inverse_unit (g : G) (Y : D) :
    (lineatorIso (r₀) g).hom.app ((j₀).obj Y) ≫
      (r₀).map ((lineatorIso (j₀) g).hom.app Y) ≫
        (e₀).unitIso.inv.app ((act D g).obj Y) =
      (act D g).map ((e₀).unitIso.inv.app Y) := by
  rw [← Category.assoc]
  exact (J.unitIso.inv.comm (Discrete.mk g) Y).trans (Category.comp_id _)

theorem Preserves.inverse {i : F ⋙ (j₀) ≅ H} (a : x.Preserves y J.toModuleFunctor i) :
    y.Preserves x J.inverse.toModuleFunctor (inverseMarking J i) := by
  intro g X
  have d : (y.iso g).hom.app X ≫ i.inv.app ((A g).obj X) =
      (act U g).map (i.inv.app X) ≫ (lineatorIso (j₀) g).hom.app (F.obj X) ≫
        (j₀).map ((x.iso g).hom.app X) := by
    apply (cancel_epi ((act U g).map (i.hom.app X))).mp
    apply (cancel_mono (i.hom.app ((A g).obj X))).mp
    erw [Category.assoc,Category.assoc,Iso.inv_hom_id_app,Category.comp_id,
      ← (act U g).map_comp_assoc,Iso.hom_inv_id_app,(act U g).map_id,Category.id_comp,
      Category.assoc]
    exact (a g X).symm
  have s (Y : C) : (inverseMarking J i).hom.app Y =
      (r₀).map (i.inv.app Y) ≫ (e₀).unitIso.inv.app (F.obj Y) := by
    change _ ≫ 𝟙 _ ≫ (e₀).unitIso.inv.app _ ≫ 𝟙 _ = _
    erw [Category.id_comp,Category.comp_id]
    rfl
  rw [s,s]
  change (lineatorIso (r₀) g).hom.app (H.obj X) ≫ (r₀).map ((y.iso g).hom.app X) ≫ _ = _
  erw [← (r₀).map_comp_assoc,d,(r₀).map_comp,(r₀).map_comp,
    Category.assoc ((r₀).map ((act U g).map (i.inv.app X))),
    ← (lineatorIso (r₀) g).hom.naturality_assoc (i.inv.app X),
    Category.assoc ((r₀).map ((lineatorIso (j₀) g).hom.app (F.obj X))),
    (e₀).unitIso.inv.naturality ((x.iso g).hom.app X),
    reassoc_of% inverse_unit J g (F.obj X),(act D g).map_comp,Category.assoc]
  rfl

end CatLib.CrossedBraiding.LiftComparison

namespace CatLib.LiftedExtension
open CategoryTheory MonoidalCategory CrossedBraiding
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {k : Type u} {G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]

/-- A crossed equivalence carrying the marking and action isomorphisms. -/
def IsEquivalent (X Y : LiftedExtension L) : Prop :=
  ∃ J : CrossedEquivalence X.extension.total.crossing Y.extension.total.crossing,
    ∃ i : X.extension.inclusion ⋙ J.equiv.toFunctor ≅ Y.extension.inclusion,
      i.hom.IsMonoidal ∧ X.lift.Preserves Y.lift J.equiv.toModuleFunctor i

variable {X Y Z : LiftedExtension L}

theorem IsEquivalent.refl (X : LiftedExtension L) : X.IsEquivalent X :=
  ⟨CrossedEquivalence.refl X.extension.total.crossing,Functor.rightUnitor X.extension.inclusion,
    inferInstanceAs (Functor.rightUnitor X.extension.inclusion).hom.IsMonoidal,
    X.lift.preserves_id⟩

theorem IsEquivalent.symm (p : X.IsEquivalent Y) : Y.IsEquivalent X := by
  obtain ⟨J,i,a,h⟩ := p
  refine ⟨J.symm,LiftComparison.inverseMarking J.equiv i,?_,h.inverse J.equiv⟩
  let e := J.equiv.toFunctor.asEquivalence
  let : e.functor.Monoidal := J.monoidal
  let := e.inverseMonoidal
  let : e.unitIso.hom.IsMonoidal := inferInstanceAs e.unit.IsMonoidal
  let F := X.extension.inclusion
  exact inferInstanceAs (Functor.whiskerRight i.inv e.inverse ≫
    (Functor.associator F e.functor e.inverse).hom ≫
    Functor.whiskerLeft F e.unitIso.inv ≫ (Functor.rightUnitor F).hom).IsMonoidal

theorem IsEquivalent.trans (p : X.IsEquivalent Y) (q : Y.IsEquivalent Z) : X.IsEquivalent Z := by
  obtain ⟨J,i,a,h⟩ := p
  obtain ⟨R,j,b,w⟩ := q
  let r := Functor.associator X.extension.inclusion J.equiv.toFunctor R.equiv.toFunctor
  refine ⟨J.trans R,r.symm ≪≫ Functor.isoWhiskerRight i R.equiv.toFunctor ≪≫ j,?_,h.trans w⟩
  exact inferInstanceAs (r.inv ≫ Functor.whiskerRight i.hom R.equiv.toFunctor ≫ j.hom).IsMonoidal

/-- Classes for a fixed lift, with equality detected by actual crossed equivalences. -/
def equivalence (L : Discrete G ⥤ BraidedAut k C) [L.Monoidal] : Setoid (LiftedExtension L) :=
  ⟨IsEquivalent,IsEquivalent.refl,IsEquivalent.symm,IsEquivalent.trans⟩

abbrev Classes (L : Discrete G ⥤ BraidedAut k C) [L.Monoidal] := Quotient (equivalence L)

abbrev classOf (X : LiftedExtension L) : Classes L := Quotient.mk _ X

theorem classOf_eq_iff : X.classOf = Y.classOf ↔ X.IsEquivalent Y := Quotient.eq

end CatLib.LiftedExtension
