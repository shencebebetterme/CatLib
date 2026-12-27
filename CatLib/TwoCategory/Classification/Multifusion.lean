/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:27:28 +08:00
-/
module
public import CatLib.TwoCategory.Classification.Multifusion.Central
public import CatLib.TwoCategory.Classification.WeakEquivalence
public import CatLib.TwoCategory.StrictEquivalence
public import CatLib.TwoCategory.Prefusion
public import CatLib.TwoCategory.Gray.LoopInterchange

@[expose] public section
open CatLib
/-!
# Multifusion 2-categories with identified centres

A multifusion 2-category is a rigid monoidal finite semisimple 2-category.  Its monoidal
structure is taken semistrict, as a linear Gray category on one object.  For a braided functor
`π : E ⥤ F` of symmetric multifusion categories, a multifusion 2-category `C` is identified with
`π` when `E` is identified with the central endomorphisms `Ω Z(C)`, `F` with the Müger centre of
`Ω C`, and the square they form with the forgetful functor commutes up to a monoidal isomorphism.

A monoidal 2-functor respects tensor products and composites up to coherent equivalence.  It is
given as a strict functor between the standard resolutions.  The monoidal equivalences that are
compatible with the identifications form a category, and its classifying space is the 3-groupoid of
identified multifusion 2-categories.

## Main definitions

* `CatLib.TwoCategory.LinearGrayCat.IsMultifusion C`: multifusion 2-categories.
* `CatLib.TwoCategory.Identification π C`: identifications of the centres of `C` with `π`.
* `CatLib.TwoCategory.IdentifiedMultifusion π`: the category of identified multifusion 2-categories and
  compatible monoidal equivalences.
* `CatLib.TwoCategory.identificationSpace π`: the 3-groupoid of identified multifusion 2-categories.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory CatLib.TensorCategory

namespace CatLib.TwoCategory

variable {k : Type w} [Field k]

/-- A linear Gray monoid is a *multifusion 2-category* when it is a rigid monoidal finite
semisimple 2-category: its underlying 2-category is finite semisimple, so has direct sums of
objects and split separable monads, and every object has a left and a right dual.

See more: dhjnppry-classification-fusion-2 p.19
See more: douglas-reutter-fusion-2-categories-4-manifolds p.37
Convention: monoidal 2-categories are semistrict, every one being equivalent to such a one by coherence; the base is any field; a dual pair has invertible 2-cells for both zigzags, no equation between them being asked. -/
structure LinearGrayCat.IsMultifusion (C : LinearGrayCat.{w, u} k (Fin 1)) : Prop where
  /-- The underlying 2-category is finite semisimple. -/
  isFiniteSemisimpleTwoCategory : IsFiniteSemisimpleTwoCategory (C.hom 0 0).Obj k
  /-- It is rigid. -/
  hasDuals : C.HasDuals

namespace LinearGrayCat

/-- In an endomorphism 2-category the classification lists the two objects
in reverse order and orients both triangle isomorphisms towards the identity. -/
theorem isDualPair_iff_isRightDual {ι : Type} (D : LinearGrayCat.{w,u} k ι)
    (i : ι) (x y : D.hom i i) :
    D.IsDualPair x y ↔ (D.tensorActions i).IsRightDual y x := by
  constructor
  · rintro ⟨e, c, ⟨a⟩, b⟩
    exact ⟨e, c, b, ⟨a.symm⟩⟩
  · rintro ⟨e, c, a, ⟨b⟩⟩
    exact ⟨e, c, ⟨b.symm⟩, a⟩

variable {B : LinearTwoCat.{w,u} k} (M : TensorActions B) (h : M.IsLinear k)

/-- Deloop two strict linear actions without choosing a cubical extension. -/
def ofTensorActions : LinearGrayCat.{w,u} k (Fin 1) where
  hom _ _ := B
  unit _ := M.tensorUnit
  tensor := M.tensorObj
  tensor_assoc := M.tensorObj_assoc
  unit_tensor := M.tensorObj_unit_left
  tensor_unit := M.tensorObj_unit_right
  left a := ⟨M.actLeft a, fun x y => ⟨h.left_add a x y, h.left_linear a x y⟩⟩
  right a := ⟨M.actRight a, fun x y => ⟨h.right_add a x y, h.right_linear a x y⟩⟩
  left_unit := M.tensorLeft_unit
  right_unit := M.tensorRight_unit
  left_tensor := M.tensorLeft_tensorLeft
  right_tensor := M.tensorRight_tensorRight
  left_right := M.tensorLeft_tensorRight
  interchange := M.interchanger
  interchange_natural_left := M.interchanger_naturality_left
  interchange_natural_right := M.interchanger_naturality_right
  interchange_comp_left := M.interchanger_comp_left
  interchange_comp_right := M.interchanger_comp_right
  left_interchange := M.tensorLeft_interchange
  right_interchange := M.tensorRight_interchange
  middle_interchange := M.interchanger_middle

/-- Taking endomorphisms recovers all the actions and their exchange. -/
@[simp] theorem tensorActions_ofTensorActions (i : Fin 1) :
    (ofTensorActions (B := B) M h).tensorActions i = M := rfl

end LinearGrayCat

namespace Gray
variable {B : Type u} [Bicategory.{u,u} B] [Strict B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  {G : MonoidStructure B}

namespace TensorLinear
variable [LocallyFiniteSemisimple k B] (h : TensorLinear k G)

/-- The one-object presentation retains the original hom categories. -/
def grayCat : LinearGrayCat.{w,u} k (Fin 1) :=
  LinearGrayCat.ofTensorActions
    (B := { Obj := B, locallyLinear := LocallyFiniteSemisimple.bicategoryLocallyLinear k })
    G.actions h

theorem hasDuals_iff : h.grayCat.HasDuals ↔ G.HasDuals := by
  have pair (x y : B) : h.grayCat.IsDualPair (i := 0) (j := 0) x y ↔ Nonempty (G.DualPair y x) :=
    (h.grayCat.isDualPair_iff_isRightDual 0 x y).trans MonoidStructure.isRightDual_iff
  constructor
  · intro d
    exact ⟨fun x => (exists_congr fun y => pair y x).mp (d (i := 0) (j := 0) x).2,
      fun x => (exists_congr fun y => pair x y).mp (d (i := 0) (j := 0) x).1⟩
  · intro d i j x
    exact ⟨(exists_congr fun y => pair x y).mpr (d.left x),
      (exists_congr fun y => pair y x).mpr (d.right x)⟩

end TensorLinear

namespace IsMultifusion

/-- The single-object presentation used by the classification theorem. -/
abbrev grayCat (h : IsMultifusion k G) : LinearGrayCat.{w,u} k (Fin 1) :=
  letI := h.finite
  TensorLinear.grayCat h.linear

theorem multifusion (h : IsMultifusion k G) : h.grayCat.IsMultifusion := by
  let := h.finite
  exact ⟨FiniteSemisimple.isFiniteSemisimpleTwoCategory (B := B) k,
    (TensorLinear.hasDuals_iff h.linear).mpr h.rigid⟩

/-- The loop braiding is independent of the chosen presentation. -/
theorem endUnitBraided (h : IsMultifusion k G) : h.grayCat.endUnitBraided 0 = G.braided :=
  G.actions_braided

end IsMultifusion
end Gray

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F]

/-- An identification of the centres of a linear Gray monoid `C`, given with a central functor from
`E`, with a braided functor `π : E ⥤ F`: braided equivalences `E ≌ Ω Z(C)` and `F ≌ Z₂(Ω C)` and a
monoidal isomorphism that fills their square with `π` and the canonical functor
`Ω Z(C) ⥤ Z₂(Ω C)` (`CatLib.TwoCategory.nonempty_identification_iff`).  The monoid `C` is a multifusion
2-category; the central functor is an equivalence from `E` to the central endomorphisms `Ω Z(C)`; a
braided linear fully faithful functor from `F` to `Ω C` has the transparent objects as essential
image, so is an equivalence `F ≃ Z₂(Ω C)`; and a monoidal isomorphism fills the square of these
functors, `π` and the forgetful functor `Ω Z(C) ⥤ Ω C`.

See more: dhjnppry-classification-fusion-2 p.9
See more: dhjnppry-classification-fusion-2 p.54
Convention: an equivalence with `Z₂(Ω C)` is given by the functor into `Ω C`. -/
structure Identification (π : E ⥤ F) [π.Braided] (C : CentralCat.{w, u} k (Fin 1) E) where
  /-- It is multifusion. -/
  isMultifusion : C.toGrayCat.IsMultifusion
  /-- The functor to the central endomorphisms is an equivalence. -/
  isEquivalence_lift : C.central.lift.IsEquivalence
  /-- The functor from `F` to the endomorphisms of the unit. -/
  centre : F ⥤ C.toGrayCat.EndUnit 0
  /-- It is braided. -/
  [centreBraided : centre.Braided]
  /-- It is linear, full and faithful. -/
  centre_linear : centre.Additive ∧ centre.Linear k ∧ centre.Full ∧ centre.Faithful
  /-- Its essential image is the Müger centre. -/
  essImage_centre : centre.essImage = mugerCenter (C.toGrayCat.EndUnit 0)
  /-- The isomorphism in the square with `π`. -/
  square : C.central.fn 0 ≅ π ⋙ centre
  /-- It is monoidal. -/
  square_isMonoidal : NatTrans.IsMonoidal square.hom

instance Identification.instCentreBraided {π : E ⥤ F} [π.Braided]
    {C : CentralCat.{w, u} k (Fin 1) E} (X : Identification π C) : X.centre.Braided :=
  X.centreBraided

/-- Identified multifusion 2-categories: linear Gray monoids with a central functor from `E` and an
identification of their centres with `π`. -/
def IdentifiedMultifusion (π : E ⥤ F) [π.Braided] :=
  Σ C : CentralCat.{w, u} k (Fin 1) E, Identification π C

namespace IdentifiedMultifusion

variable {π : E ⥤ F} [π.Braided]

/-- The 2-category with its central functor. -/
abbrev toCentralCat (X : IdentifiedMultifusion.{w, u} (k := k) π) : CentralCat.{w, u} k (Fin 1) E :=
  X.1

/-- The identification. -/
abbrev identification (X : IdentifiedMultifusion.{w, u} (k := k) π) :
    Identification π X.toCentralCat :=
  X.2

/-- The functor from `F` to the endomorphisms of the unit of the resolution. -/
abbrev centre (X : IdentifiedMultifusion.{w, u} (k := k) π) :
    F ⥤ X.toCentralCat.resolution.toGrayCat.EndUnit 0 :=
  X.identification.centre ⋙ LinearGrayCat.endSection _ 0

/-- The isomorphism in the square with `π`, on the resolution. -/
abbrev squareIso (X : IdentifiedMultifusion.{w, u} (k := k) π) :
    X.toCentralCat.resolution.central.fn 0 ≅ π ⋙ X.centre :=
  CategoryTheory.Functor.isoWhiskerRight X.identification.square (LinearGrayCat.endSection _ 0)

/-- A *compatible monoidal equivalence* between identified multifusion 2-categories: a weak monoidal
2-functor whose underlying 2-functor is an equivalence, with monoidal isomorphisms between the
functors from `E` to the central endomorphisms and between those from `F` to the Müger centres,
which agree along `π`. These are the strict compatible equivalences out of the standard resolution
(`CatLib.TwoCategory.IdentifiedMultifusion.Hom.existsUnique_value`), and the strict ones alone have the
same classifying space
(`CatLib.TwoCategory.IdentifiedMultifusion.isWeakEquivalence_nerveMap_toIdentified`).
Up to homotopy they are the weak monoidal 2-functors with such compatibilities, up to equivalence:
each of those is induced by one of these
(`CatLib.TwoCategory.IdentifiedMultifusion.WeakHom.exists_induces`), and two of these induce equivalent
ones exactly when they are homotopic
(`CatLib.TwoCategory.IdentifiedMultifusion.equiv_iff_of_induces`). This comparison is up to homotopy,
without the 2- and 3-morphisms.

See more: dhjnppry-classification-fusion-2 p.13
See more: dhjnppry-classification-fusion-2 p.9
See more: dhjnppry-classification-fusion-2 p.22
Convention: a weak monoidal 2-functor is given as the strict functor between the standard resolutions that it induces, which is any one preserving generators; monoidal 2-categories are semistrict. -/
structure Hom (X Y : IdentifiedMultifusion.{w, u} (k := k) π) where
  /-- The monoidal 2-functor with its compatibility on central endomorphisms. -/
  toHom : CentralCat.Hom X.toCentralCat.resolution Y.toCentralCat.resolution
  /-- It preserves generators. -/
  preservesGenerators : LinearGrayCat.PreservesGenerators toHom.functor
  /-- The underlying 2-functor is an equivalence. -/
  isEquivalence : (toHom.functor.fn 0 0).IsEquivalence
  /-- The compatibility on Müger centres. -/
  centreIso : X.centre ⋙ toHom.functor.endMap 0 ≅ Y.centre
  /-- It is monoidal. -/
  isMonoidal : NatTrans.IsMonoidal centreIso.hom
  /-- The two compatibilities agree along `π`. -/
  square (e : E) : (toHom.functor.endMap 0).map (X.squareIso.hom.app e) ≫
      centreIso.hom.app (π.obj e) =
    (toHom.compat.iso 0).hom.app e ≫ Y.squareIso.hom.app e

/-- Equivalences with the same 2-functor and the same compatibilities are equal. -/
theorem Hom.ext' {X Y : IdentifiedMultifusion.{w, u} (k := k) π} {f g : Hom X Y}
    (h : f.toHom = g.toHom) (h' : ∀ z, HEq (f.centreIso.hom.app z) (g.centreIso.hom.app z)) :
    f = g := by
  obtain ⟨F, _, hF, i, hi, hs⟩ := f
  obtain ⟨G, _, hG, j, hj, ht⟩ := g
  dsimp only at h h'
  subst h
  obtain rfl : i = j := Iso.ext (NatTrans.ext (funext fun z => eq_of_heq (h' z)))
  rfl

/-- The identity preserves generators. -/
theorem preservesGenerators_id (X : IdentifiedMultifusion.{w, u} (k := k) π) :
    LinearGrayCat.PreservesGenerators (CentralCat.Hom.id X.toCentralCat.resolution).functor :=
  LinearGrayCat.preservesGenerators_id

/-- The identity is an equivalence. -/
theorem isEquivalence_id (X : IdentifiedMultifusion.{w, u} (k := k) π) :
    ((CentralCat.Hom.id X.toCentralCat.resolution).functor.fn 0 0).IsEquivalence :=
  LinearTwoFun.isEquivalence_id _

/-- The compatibility of the identity on Müger centres is monoidal. -/
theorem isMonoidal_id (X : IdentifiedMultifusion.{w, u} (k := k) π) :
    NatTrans.IsMonoidal (F₁ := X.centre ⋙
        (CentralCat.Hom.id X.toCentralCat.resolution).functor.endMap 0)
      (F₂ := X.centre)
      (CategoryTheory.Functor.rightUnitor X.centre).hom :=
  ⟨by
    rw [CategoryTheory.Functor.LaxMonoidal.comp_ε, LinearGrayCat.Functor.endMap_ε]
    exact (Category.comp_id _).trans (Category.id_comp _), fun a b => by
    rw [CategoryTheory.Functor.LaxMonoidal.comp_μ, LinearGrayCat.Functor.endMap_μ]
    refine ((Category.comp_id _).trans (Category.id_comp _)).trans ?_
    exact ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
      (Category.id_comp _)).symm⟩

/-- The compatibilities of the identity agree along `π`. -/
theorem square_id (X : IdentifiedMultifusion.{w, u} (k := k) π) (e : E) :
    ((CentralCat.Hom.id X.toCentralCat.resolution).functor.endMap 0).map
        (X.squareIso.hom.app e) ≫
        (CategoryTheory.Functor.rightUnitor X.centre).hom.app (π.obj e) =
      ((CentralCat.Hom.id X.toCentralCat.resolution).compat.iso 0).hom.app e ≫
        X.squareIso.hom.app e :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The identity. -/
protected def Hom.id (X : IdentifiedMultifusion.{w, u} (k := k) π) : Hom X X where
  toHom := .id X.toCentralCat.resolution
  preservesGenerators := preservesGenerators_id X
  isEquivalence := isEquivalence_id X
  centreIso := CategoryTheory.Functor.rightUnitor _
  isMonoidal := isMonoidal_id X
  square := square_id X

variable {X Y Z : IdentifiedMultifusion.{w, u} (k := k) π}

/-- The compatibility of a composite on Müger centres. -/
def compIso (f : Hom X Y) (g : Hom Y Z) :
    X.centre ⋙ (f.toHom.comp g.toHom).functor.endMap 0 ≅ Z.centre :=
  CategoryTheory.Functor.isoWhiskerLeft X.centre
      (CentralCat.endMapCompIso f.toHom g.toHom 0) ≪≫
    (CategoryTheory.Functor.associator X.centre (f.toHom.functor.endMap 0)
      (g.toHom.functor.endMap 0)).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight f.centreIso (g.toHom.functor.endMap 0) ≪≫ g.centreIso

/-- A component of the compatibility of a composite. -/
theorem compIso_app (f : Hom X Y) (g : Hom Y Z) (z : F) : (compIso f g).hom.app z =
    eqToHom (Functor.congr_obj (CentralCat.endMap_comp_eq f.toHom g.toHom 0) _) ≫
      (g.toHom.functor.endMap 0).map (f.centreIso.hom.app z) ≫ g.centreIso.hom.app z := by
  simp [compIso, CentralCat.endMapCompIso]

/-- The compatibility of a composite is monoidal. -/
theorem isMonoidal_compIso (f : Hom X Y) (g : Hom Y Z) :
    NatTrans.IsMonoidal (compIso f g).hom := by
  have := f.isMonoidal
  have := g.isMonoidal
  have := CentralCat.endMapCompIso_isMonoidal f.toHom g.toHom 0
  dsimp only [compIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.isoWhiskerLeft_hom,
    CategoryTheory.Functor.isoWhiskerRight_hom]
  infer_instance

/-- The composite preserves generators. -/
theorem preservesGenerators_comp (f : Hom X Y) (g : Hom Y Z) :
    LinearGrayCat.PreservesGenerators (f.toHom.comp g.toHom).functor :=
  f.preservesGenerators.comp g.preservesGenerators

/-- The composite is an equivalence. -/
theorem isEquivalence_comp (f : Hom X Y) (g : Hom Y Z) :
    ((f.toHom.comp g.toHom).functor.fn 0 0).IsEquivalence :=
  f.isEquivalence.comp g.isEquivalence

/-- The compatibilities of a composite agree along `π`. -/
theorem square_comp (f : Hom X Y) (g : Hom Y Z) (e : E) :
    ((f.toHom.comp g.toHom).functor.endMap 0).map (X.squareIso.hom.app e) ≫
        (compIso f g).hom.app (π.obj e) =
      ((f.toHom.comp g.toHom).compat.iso 0).hom.app e ≫ Z.squareIso.hom.app e := by
  have hf := congrArg (g.toHom.functor.endMap 0).map (f.square e)
  rw [Functor.map_comp, Functor.map_comp] at hf
  refine (congrArg₂ (· ≫ ·) (CentralCat.endMap_comp_map f.toHom g.toHom _)
    (compIso_app f g _)).trans ?_
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine Eq.trans (congrArg (eqToHom _ ≫ ·) ?_) (((congrArg (· ≫ _)
    (CentralCat.comp_app f.toHom g.toHom 0 e)).trans (Category.assoc _ _ _)).trans
      (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _))).symm
  rw [← g.square e, reassoc_of% hf]

/-- The composite of two compatible monoidal equivalences. -/
def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  toHom := f.toHom.comp g.toHom
  preservesGenerators := preservesGenerators_comp f g
  isEquivalence := isEquivalence_comp f g
  centreIso := compIso f g
  isMonoidal := isMonoidal_compIso f g
  square := square_comp f g

private theorem eqToHom_shift {C : Type*} [Category C] {a a' a'' b m m' n : C} (h₁ : a = a')
    (h₂ : a' = a'') (h₃ : a = b) (h₄ : b = a'') (f : a'' ⟶ m) (h₅ : m = m') (h₆ : m' = m)
    (g : m ⟶ n) : eqToHom h₁ ≫ eqToHom h₂ ≫ f ≫ g =
      eqToHom h₃ ≫ (eqToHom h₄ ≫ f ≫ eqToHom h₅) ≫ eqToHom h₆ ≫ g := by
  subst h₁; subst h₂; subst h₃; subst h₅; simp

theorem id_comp (f : Hom X Y) : (Hom.id X).comp f = f :=
  Hom.ext' (Category.id_comp (obj := CentralCat k _ E) f.toHom) fun _ => heq_of_eq <|
    (compIso_app _ _ _).trans <| (Category.id_comp _).trans <|
      (congrArg (· ≫ _) ((f.toHom.functor.endMap 0).map_id _)).trans (Category.id_comp _)

theorem comp_id (f : Hom X Y) : f.comp (Hom.id Y) = f :=
  Hom.ext' (Category.comp_id (obj := CentralCat k _ E) f.toHom) fun _ => heq_of_eq <|
    (compIso_app _ _ _).trans <| (Category.id_comp _).trans (Category.comp_id _)

theorem assoc {W : IdentifiedMultifusion.{w, u} (k := k) π} (f : Hom W X) (g : Hom X Y)
    (h : Hom Y Z) : (f.comp g).comp h = f.comp (g.comp h) :=
  Hom.ext' (Category.assoc (obj := CentralCat k _ E) f.toHom g.toHom h.toHom) fun z => by
    refine heq_of_eq ((compIso_app (f.comp g) h z).trans
      (Eq.trans ?_ (compIso_app f (g.comp h) z).symm))
    have h₁ := (congrArg (h.toHom.functor.endMap 0).map (compIso_app f g z)).trans
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (eqToHom_map _ _)
        (Functor.map_comp _ _ _)))
    refine (congrArg (fun t => eqToHom _ ≫ t ≫ h.centreIso.hom.app z) h₁).trans ?_
    refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (congrArg₂ (· ≫ ·)
      (CentralCat.endMap_comp_map g.toHom h.toHom _).symm (compIso_app g h z).symm))
    exact (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _)).trans
      ((congrArg (eqToHom _ ≫ eqToHom _ ≫ ·) (Category.assoc _ _ _)).trans (eqToHom_shift ..))

/-- Identified multifusion 2-categories and compatible monoidal equivalences form a category. -/
instance category : Category (IdentifiedMultifusion.{w, u} (k := k) π) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc

end IdentifiedMultifusion

/-- The 3-groupoid of multifusion 2-categories identified with `π`, as a space: the classifying
space of the compatible monoidal equivalences.  By theorem
`Supplements.IdentificationSpace.areEquivalent_identificationSpace` it is equivalent to the space
of their homotopy coherent simplices, whose triangles are filled by equivalences between compatible
monoidal equivalences and whose tetrahedra are filled by equivalences between these.  Its points are
the identified multifusion 2-categories, and its paths are strings of compatible monoidal
equivalences and inverses of such.

See more: dhjnppry-classification-fusion-2 p.9
See more: dhjnppry-classification-fusion-2 p.13
See more: dhjnppry-classification-fusion-2 p.54
Convention: a 3-groupoid is a space up to weak equivalence, here a simplicial set that is not itself fibrant; the groupoid of the objects of a homotopy theory is the classifying space of their equivalences, whose higher morphisms are homotopies and no cells of their own; 2-categories are semistrict models. -/
def identificationSpace (π : E ⥤ F) [π.Braided] : SSet :=
  nerve (IdentifiedMultifusion.{w, u} (k := k) π)

end CatLib.TwoCategory
