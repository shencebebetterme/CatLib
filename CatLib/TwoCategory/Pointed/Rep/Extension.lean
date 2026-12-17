/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:46:06 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Rep.Basic
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso
public import CatLib.TwoCategory.TwoVect.Module.Induced

/-! # Extending intertwiners from homogeneous lines

A monoidal functor `e : A ⥤ C` whose objects label the simple classes of
a split multifusion category determines the intertwiners between any two
`C`-modules. The proof extends their lineators by linearity from the
chosen representatives. Naturality, associativity and the unit equation
are tested on those same representatives. No fullness of `e` as a
functor of ordinary categories is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.WeakAction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v t w

variable {k : Type u} [Field k] {A : Type t} [Category.{v} A] [MonoidalCategory A]
    {C : Type w} [Category.{u} C] [MultifusionCategory k C]
    {e : A ⥤ C} [e.Monoidal]

/-- A skeletal labelling of the simple classes by objects of `A`. -/
structure Labels (e : A ⥤ C) where
  index : A ≃ SimpleClass C
  comparison : ∀ i : SimpleClass C, e.obj (index.symm i) ≅ i.rep

namespace Labels

variable (l : Labels (k := k) e)

include l in
omit [e.Monoidal] [MonoidalCategory A] in
/-- Joint detection of maps out of additive functors by all labels. -/
theorem map_ext {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
    {X : C} {Y : D} {a b : F.obj X ⟶ Y}
    (h : ∀ (x : A) (f : e.obj x ⟶ X), F.map f ≫ a = F.map f ≫ b) : a = b := by
  apply Semisimple.map_ext_simple F (IsMultifusionCategory.semisimple k X)
  intro i f
  apply (cancel_epi (F.map (l.comparison i).hom)).mp
  rw [← F.map_comp_assoc, ← F.map_comp_assoc]
  exact h _ ((l.comparison i).hom ≫ f)

variable {M N : ModCat.{u,u+1} k C}

local instance actionAdditive (m : M) : (actionRight C m).Additive :=
  Functor.additive_of_preserves_binary_products _

include l in
omit [e.Monoidal] [MonoidalCategory A] in
/-- A natural transformation is a module transformation exactly when
it intertwines the action at the labels. -/
theorem modification_iff {F G : M ⟶ N} (s : F.obj.toFunctor ⟶ G.obj.toFunctor) :
    IsModuleNatTrans C s ↔
      ∀ (x : A) (m : M), μₗ F.obj.toFunctor (e.obj x) m ≫ s.app (e.obj x ⊙ₗ m) =
        e.obj x ⊴ₗ s.app m ≫ μₗ G.obj.toFunctor (e.obj x) m := by
  refine ⟨fun h x => h (e.obj x), ?_⟩
  intro h X m
  apply l.map_ext (actionRight C (F.obj.toFunctor.obj m))
  intro x a
  change a ⊵ₗ F.obj.toFunctor.obj m ≫ _ = a ⊵ₗ F.obj.toFunctor.obj m ≫ _
  rw [μₗ_naturality_left_assoc, s.naturality, ← Category.assoc, h, Category.assoc,
    ← μₗ_naturality_left, ← Category.assoc, action_exchange, Category.assoc]

include l in
/-- Restriction is full on modifications. -/
theorem full (M N : ModCat.{u,u+1} k C) : (restriction e M N).Full where
  map_surjective {F G} s := by
    have h : IsModuleNatTrans C (show F.obj.toFunctor ⟶ G.obj.toFunctor from s.hom.hom) :=
      (l.modification_iff (F := F) (G := G) s.hom.hom).mpr s.hom.comm
    exact ⟨ObjectProperty.homMk (⟨s.hom.hom, h⟩ : F.obj ⟶ G.obj), rfl⟩

instance faithful (M N : ModCat.{u,u+1} k C) : (restriction e M N).Faithful where
  map_injective h :=
    ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext (congrArg (fun s => s.hom.hom) h))

variable (sp : IsSplit k C)
    (F : restrict e M ⟶ restrict e N)

/-- The underlying linear functor of the given intertwiner. -/
abbrev carrierFunctor : M.carrier ⥤ N.carrier := F.obj.toFunctor
local notation "J" => carrierFunctor F

local instance additive : (J).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ F.property.1

local instance linear : (J).Linear k := F.property.2

/-- The given lineator at a label, written using the ambient action. -/
def comparisonAt (x : A) (m : M) :
    e.obj x ⊙ₗ (J).obj m ≅ (J).obj (e.obj x ⊙ₗ m) :=
  Functor.LeftLinear.μₗIso F.obj.toFunctor x m

/-- Transport the lineator to the selected representative of a simple class. -/
def onSimple (m : M) (i : SimpleClass C) : i.rep ⊙ₗ (J).obj m ≅ (J).obj (i.rep ⊙ₗ m) :=
  (actionRight C ((J).obj m)).mapIso (l.comparison i).symm ≪≫
    comparisonAt F _ m ≪≫ (actionRight C m ⋙ J).mapIso (l.comparison i)

/-- The comparison extends uniquely to a natural isomorphism of additive
functors on the acting category. -/
def extension (m : M) : actionRight C ((J).obj m) ≅ actionRight C m ⋙ J :=
  Semisimple.isoOfSimpleComponents k sp (IsMultifusionCategory.semisimple k)
    _ _ (onSimple l F m)

def lineator (X : C) (m : M) : X ⊙ₗ (J).obj m ⟶ (J).obj (X ⊙ₗ m) :=
  (l.extension sp F m).hom.app X

instance lineator_isIso (X : C) (m : M) : IsIso (l.lineator sp F X m) :=
  ((l.extension sp F m).app X).isIso_hom

@[reassoc] theorem natural_left {X Y : C} (f : X ⟶ Y) (m : M) :
    f ⊵ₗ (J).obj m ≫ l.lineator sp F Y m =
      l.lineator sp F X m ≫ (J).map (f ⊵ₗ m) :=
  (l.extension sp F m).hom.naturality f

theorem at_label (x : A) (m : M) :
    l.lineator sp F (e.obj x) m = (comparisonAt F x m).hom := by
  obtain ⟨i, rfl⟩ := l.index.symm.surjective x
  let c := l.comparison i
  apply (cancel_mono ((J).map (c.hom ⊵ₗ m))).mp
  rw [← natural_left]
  have w : l.lineator sp F i.rep m = (l.onSimple F m i).hom :=
    Semisimple.isoOfSimpleComponents_hom_app k sp (IsMultifusionCategory.semisimple k)
      (actionRight C ((J).obj m)) (actionRight C m ⋙ J) (onSimple l F m) i
  rw [w]
  change c.hom ⊵ₗ _ ≫ c.inv ⊵ₗ _ ≫ _ ≫ _ = _
  rw [hom_inv_actionHomLeft_assoc]
  rfl

@[reassoc] theorem from_label (x : A) {X : C} (f : e.obj x ⟶ X) (m : M) :
    f ⊵ₗ (J).obj m ≫ l.lineator sp F X m =
      (comparisonAt F x m).hom ≫ (J).map (f ⊵ₗ m) := by
  rw [natural_left, at_label]

theorem natural_right (X : C) {m n : M} (g : m ⟶ n) :
    X ⊴ₗ (J).map g ≫ l.lineator sp F X n = l.lineator sp F X m ≫ (J).map (X ⊴ₗ g) := by
  apply l.map_ext (actionRight C ((J).obj m))
  intro x f
  change f ⊵ₗ (J).obj m ≫ _ = f ⊵ₗ (J).obj m ≫ _
  have a : e.obj x ⊴ₗ (J).map g ≫ (comparisonAt F x n).hom =
      (comparisonAt F x m).hom ≫ (J).map (e.obj x ⊴ₗ g) :=
    μₗ_naturality_right F.obj.toFunctor x g
  rw [← action_exchange_assoc, from_label, ← Category.assoc, a, Category.assoc,
    from_label_assoc, ← (J).map_comp, ← (J).map_comp, action_exchange]

theorem unit (m : M) : (λₗ[C] ((J).obj m)).hom =
    l.lineator sp F (𝟙_ C) m ≫ (J).map (λₗ[C] m).hom := by
  apply (cancel_epi (η e ⊵ₗ (J).obj m)).mp
  rw [from_label_assoc, ← (J).map_comp]
  exact μₗ_unitality (C := A) F.obj.toFunctor m

private theorem tensor_test {x y : A} {X Y : C} (f : e.obj x ⟶ X) (g : e.obj y ⟶ Y)
    (p : M) :
    (δ e x y ≫ (f ⊗ₘ g)) ⊵ₗ p ≫ (αₗ X Y p).hom =
      (δ e x y ⊵ₗ p ≫ (αₗ (e.obj x) (e.obj y) p).hom) ≫
        e.obj x ⊴ₗ g ⊵ₗ p ≫ f ⊵ₗ (Y ⊙ₗ p) := by
  rw [comp_actionHomLeft_assoc, Category.assoc]
  congr 1
  simpa only [actionHom_def', actionHomRight_id, Category.id_comp] using
    actionAssocIso_hom_naturality f g (𝟙 p)

/-- Check the tensor diagram on two independent homogeneous inputs. -/
theorem assoc (X Y : C) (m : M) :
    l.lineator sp F (X ⊗ Y) m ≫ (J).map (αₗ X Y m).hom =
      (αₗ X Y ((J).obj m)).hom ≫ X ⊴ₗ l.lineator sp F Y m ≫ l.lineator sp F X (Y ⊙ₗ m) := by
  apply l.map_ext (tensorRight Y ⋙ actionRight C ((J).obj m))
  intro x i
  apply l.map_ext (tensorLeft (e.obj x) ⋙ actionRight C ((J).obj m))
  intro y j
  let f := δ e x y ≫ (i ⊗ₘ j)
  have h : (comparisonAt F (x ⊗ y) m).hom ≫
      (J).map (δ e x y ⊵ₗ m ≫ (αₗ (e.obj x) (e.obj y) m).hom) =
      (δ e x y ⊵ₗ (J).obj m ≫ (αₗ (e.obj x) (e.obj y) ((J).obj m)).hom) ≫
        e.obj x ⊴ₗ (comparisonAt F y m).hom ≫ (comparisonAt F x (e.obj y ⊙ₗ m)).hom :=
    μₗ_associativity F.obj.toFunctor x y m
  have w : e.obj x ⊴ₗ (J).map (j ⊵ₗ m) ≫ (comparisonAt F x (Y ⊙ₗ m)).hom =
      (comparisonAt F x (e.obj y ⊙ₗ m)).hom ≫ (J).map (e.obj x ⊴ₗ j ⊵ₗ m) :=
    μₗ_naturality_right F.obj.toFunctor x (j ⊵ₗ m)
  apply (cancel_epi (δ e x y ⊵ₗ (J).obj m)).mp
  change δ e x y ⊵ₗ _ ≫ (e.obj x ◁ j) ⊵ₗ _ ≫ (i ▷ Y) ⊵ₗ _ ≫ _ =
    δ e x y ⊵ₗ _ ≫ (e.obj x ◁ j) ⊵ₗ _ ≫ (i ▷ Y) ⊵ₗ _ ≫ _
  have combine : e.obj x ◁ j ≫ i ▷ Y = i ⊗ₘ j := (tensorHom_def' i j).symm
  simp only [← comp_actionHomLeft_assoc, combine]
  rw [← Category.assoc, from_label, Category.assoc, ← (J).map_comp,
    tensor_test i j m, (J).map_comp, ← Category.assoc, h,
    ← Category.assoc (f ⊵ₗ _), tensor_test i j _]
  simp only [Category.assoc]
  rw [← action_exchange_assoc, from_label, ← actionHomRight_comp_assoc, from_label,
    actionHomRight_comp_assoc, reassoc_of% w, (J).map_comp]

/-- Extend an intertwiner without changing its underlying functor. -/
def lift : M ⟶ N := by
  letI : (J).LaxLeftLinear C := {
    μₗ := lineator l sp F
    μₗ_naturality_left := fun f m => natural_left l sp F f m
    μₗ_naturality_right := fun X {_ _} g => natural_right l sp F X g
    μₗ_associativity := assoc l sp F
    μₗ_unitality := unit l sp F }
  let (X : C) (m : M) : IsIso (μₗ J X m) := lineator_isIso l sp F X m
  exact ⟨{ toFunctor := J, linear := ModuleInternalHom.leftLinearOfIsIso (C := C) J }, F.property⟩

/-- Restricting the lift recovers the given intertwiner by the identity
natural isomorphism. -/
def recover : (restriction e M N).obj (l.lift sp F) ≅ F := by
  let a : ((restriction e M N).obj (l.lift sp F)).obj.toFunctor ≅ F.obj.toFunctor :=
    Iso.refl _
  have h : IsModuleNatTrans A a.hom := by
    intro x m
    change l.lineator sp F (e.obj x) m ≫ 𝟙 _ =
      e.obj x ⊴ₗ 𝟙 ((J).obj m) ≫ (comparisonAt F x m).hom
    erw [Category.comp_id, actionHomRight_id, Category.id_comp, at_label]
  exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk a h (IsModuleNatTrans.inv a h))

include l sp in
/-- Restriction is an equivalence on each hom category. -/
theorem isEquivalence (M N : ModCat.{u,u+1} k C) :
    (restriction e M N).IsEquivalence where
  full := l.full M N
  essSurj := ⟨fun F => ⟨l.lift sp F, ⟨l.recover sp F⟩⟩⟩

end Labels
end CatLib.TwoCategory.Pointed.WeakAction
