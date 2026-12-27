/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:28:23 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedLiftChange

/-! # Descending translations along a fully faithful marking

An objectwise lifting of the translations by braided equivalences along
a fully faithful tensor functor uniquely determines tensorators. The
associativity constraint of the ambient action descends with them.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory CategoricalGroupAction BraidedAutEquivClass
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {k C D : Type*} [Field k] [Category* C] [BraidedFusionCategory k C]
    [Category* D] [FusionCategory k D] (G : Type*) [Group G]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    (F : C ⥤ D) [F.Monoidal]

/-- The translates of a marking are marked by braided autoequivalences. -/
structure MarkedTranslations where
  translation : G → LinearBraidedEquivalence k C C
  iso (g : G) : F ⋙ act D g ≅ (translation g).equiv.functor ⋙ F
  monoidal (g : G) : (iso g).hom.IsMonoidal

namespace MarkedTranslations
variable {G F} (b : MarkedTranslations (k := k) G F)
local notation "T" g:max => act D g
abbrev action (g : G) := (b.translation g).equiv.functor
instance (g : G) : (b.action g).Braided := (b.translation g).braided
attribute [instance] monoidal

/-- Compare a composite of two action functors with a single translation,
after applying the marking. -/
def comparison (g h : G) : (b.action h ⋙ b.action g) ⋙ F ≅ b.action (g*h) ⋙ F :=
  Functor.associator (b.action h) (b.action g) F ≪≫
    Functor.isoWhiskerLeft _ (b.iso g).symm ≪≫ (Functor.associator (b.action h) F (T g)).symm ≪≫
    Functor.isoWhiskerRight (b.iso h).symm _ ≪≫ Functor.associator F (T h) (T g) ≪≫
    Functor.isoWhiskerLeft F (mulIso D g h) ≪≫ b.iso (g*h)

instance (g h : G) : (b.comparison g h).hom.IsMonoidal :=
  inferInstanceAs ((Functor.associator (b.action h) (b.action g) F).hom ≫
    Functor.whiskerLeft (b.action h) (b.iso g).inv ≫ (Functor.associator (b.action h) F (T g)).inv ≫
    Functor.whiskerRight (b.iso h).inv (T g) ≫ (Functor.associator F (T h) (T g)).hom ≫
    Functor.whiskerLeft F (mulIso D g h).hom ≫ (b.iso (g*h)).hom).IsMonoidal

variable [F.Full] [F.Faithful]

def mul (g h : G) : b.action h ⋙ b.action g ≅ b.action (g*h) :=
  (existsUnique_monoidalIso_of_whiskerRight F (b.comparison g h)).choose

instance (g h : G) : (b.mul g h).hom.IsMonoidal :=
  (existsUnique_monoidalIso_of_whiskerRight F (b.comparison g h)).choose_spec.1.1

@[reassoc] theorem multiply (g h : G) (X : C) :
    (T g).map ((b.iso h).hom.app X) ≫ (b.iso g).hom.app ((b.action h).obj X) ≫
        F.map ((b.mul g h).hom.app X) =
      (mulIso D g h).hom.app (F.obj X) ≫ (b.iso (g*h)).hom.app X := by
  have e : F.map ((b.mul g h).hom.app X) = (b.comparison g h).hom.app X :=
    NatTrans.congr_app (existsUnique_monoidalIso_of_whiskerRight F (b.comparison g h)).choose_spec.1.2 X
  rw [e]
  change _ ≫ _ ≫ 𝟙 _ ≫ (b.iso g).inv.app ((b.action h).obj X) ≫ 𝟙 _ ≫
    (T g).map ((b.iso h).inv.app X) ≫ 𝟙 _ ≫ (mulIso D g h).hom.app (F.obj X) ≫
      (b.iso (g*h)).hom.app X = _
  simp only [Category.id_comp,Iso.hom_inv_id_app_assoc,← (T g).map_comp_assoc,
    Iso.hom_inv_id_app,CategoryTheory.Functor.map_id]

def classes : G →* BraidedAutEquivClass k C := by
  let f g := BraidedAutEquivClass.of (b.translation g)
  have t (g h : G) : f (g*h) = f g * f h :=
    (BraidedAutEquivClass.of_eq_iff.mpr ⟨b.mul g h,(inferInstance : (b.mul g h).hom.IsMonoidal)⟩).symm
  exact {
    toFun := f
    map_one' := mul_left_cancel ((t 1 1).symm.trans (by rw [one_mul,mul_one]))
    map_mul' := t }

def representatives : Representatives b.classes :=
  ⟨b.translation,fun _ => rfl⟩

def comparisons : b.representatives.Comparisons where
  iso := b.mul
  monoidal g h := inferInstanceAs (b.mul g h).hom.IsMonoidal

omit [F.Full] [F.Faithful] in
theorem reindex {g h : G} (p : g = h) (X : C) :
    (b.iso g).hom.app X ≫ F.map (eqToHom (congrArg (fun j => (b.action j).obj X) p)) =
      eqToHom (congrArg (fun j => (T j).obj (F.obj X)) p) ≫ (b.iso h).hom.app X := by
  subst h
  simp

theorem associative : b.comparisons.Associative := by
  intro g h i
  apply Iso.ext
  apply NatTrans.ext
  funext X
  let m := b.comparisons
  change (b.mul g h).hom.app ((b.action i).obj X) ≫ m.cmp (g*h) i _ (mul_assoc g h i) X =
    𝟙 _ ≫ (b.action g).map ((b.mul h i).hom.app X) ≫ (b.mul g (h*i)).hom.app X
  rw [m.cmp_transport,Category.id_comp]
  apply F.map_injective
  let V := (b.action i).obj X
  let z := (T g).map ((T h).map ((b.iso i).hom.app X)) ≫
    (T g).map ((b.iso h).hom.app V) ≫ (b.iso g).hom.app ((b.action h).obj V)
  apply (cancel_epi z).mp
  simp only [z,F.map_comp,Category.assoc]
  erw [b.multiply_assoc g h V,(mulIso D g h).hom.naturality_assoc ((b.iso i).hom.app X),
    b.multiply_assoc (g*h) i X,b.reindex (mul_assoc g h i),
    ← (b.iso g).hom.naturality_assoc ((b.mul h i).hom.app X),
    ← (T g).map_comp_assoc ((b.iso h).hom.app V),
    ← (T g).map_comp_assoc ((T h).map ((b.iso i).hom.app X)),b.multiply h i X,
    (T g).map_comp,Category.assoc,b.multiply g (h*i) X,mulIso_assoc_assoc]
  rfl

def lift : Lift b.classes := b.associative.lift

def liftComparison : LiftComparison F b.lift.braidedFunctor where
  iso := b.iso
  monoidal g := b.monoidal g
  product g h X := (b.multiply g h X).symm

end MarkedTranslations
end CatLib.CrossedBraiding
