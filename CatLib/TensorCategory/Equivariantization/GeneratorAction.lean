/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:14:26 +08:00
-/
module

public import CatLib.CategoryTheory.RetractGenerators
public import CatLib.CategoryTheory.Monoidal.Polyad.Group

/-!
# Extending a group action from morphisms of generators

An action on a category that fixes objects strictly can be extended
to the closure under retracts, where it fixes each of the original
objects up to coherent isomorphisms. The multiplication and unit
isomorphisms are forced by these equivariant structures.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Functor
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A group action on all the morphisms of a family of retract generators. -/
structure GeneratorAction (G : Type*) [Group G] {I C : Type*} [Category* C] (J : I → C) where
  dense : GeneratesByRetracts J
  move (g : G) {i j : I} (f : J i ⟶ J j) : J i ⟶ J j
  id (g : G) (i : I) : move g (𝟙 (J i)) = 𝟙 _
  comp (g : G) {i j l : I} (f : J i ⟶ J j) (p : J j ⟶ J l) :
    move g (f ≫ p) = move g f ≫ move g p
  one {i j : I} (f : J i ⟶ J j) : move 1 f = f
  mul (g h : G) {i j : I} (f : J i ⟶ J j) : move g (move h f) = move (g * h) f

namespace GeneratorAction

variable {G I C : Type*} [Group G] [Category* C] {J : I → C} (s : GeneratorAction G J)

local notation "L" => inducedFunctor J
local notation "ff" => fullyFaithfulInducedFunctor J

/-- The action on the full subcategory on the original objects. -/
def onImage (g : G) : InducedCategory C J ⥤ C where
  obj i := J i
  map f := s.move g f.hom
  map_id := s.id g
  map_comp f p := s.comp g f.hom p.hom

variable [IsIdempotentComplete C]

/-- Extend the functors to the entire category. -/
def translate (g : G) : C ⥤ C := RetractExtension.extend L ff s.dense (s.onImage g)

/-- The comparison between a translated generator and the original. -/
def u (g : G) (i : I) : (s.translate g).obj (J i) ≅ J i :=
  (RetractExtension.iso L ff s.dense (s.onImage g)).app i

@[reassoc] theorem map_u (g : G) {i j : I} (f : J i ⟶ J j) :
    (s.translate g).map f ≫ (s.u g j).hom = (s.u g i).hom ≫ s.move g f :=
  (RetractExtension.iso L ff s.dense (s.onImage g)).hom.naturality (InducedCategory.homMk f)

/-- The comparison at one is determined by the given trivial action
of one on all maps between generators. -/
def unit : s.translate 1 ≅ 𝟭 C :=
  s.dense.extendIso (F := s.translate 1) (H := 𝟭 C) (s.u 1)
    fun f => by rw [map_u, s.one]; rfl

@[simp] theorem unit_hom (i : I) : s.unit.hom.app (J i) = (s.u 1 i).hom :=
  GeneratesByRetracts.extendIso_hom ..

theorem product_comm (g h : G) {l : G} (e : g * h = l) {i j} (f : J i ⟶ J j) :
    (s.translate h ⋙ s.translate g).map f ≫
      ((s.translate g).mapIso (s.u h j) ≪≫ s.u g j ≪≫ (s.u l j).symm).hom =
      ((s.translate g).mapIso (s.u h i) ≪≫ s.u g i ≪≫ (s.u l i).symm).hom ≫ (s.translate l).map f := by
    apply (cancel_mono (s.u l j).hom).mp
    simp only [Functor.comp_map, Iso.trans_hom, mapIso_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, map_u, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp_assoc, map_u, Functor.map_comp, Category.assoc, map_u, s.mul, e]

/-- Multiplication on the closure under retracts. -/
def product (g h : G) {l : G} (e : g * h = l) : s.translate h ⋙ s.translate g ≅ s.translate l :=
  s.dense.extendIso (F := s.translate h ⋙ s.translate g) (H := s.translate l)
    (fun i => (s.translate g).mapIso (s.u h i) ≪≫ s.u g i ≪≫ (s.u l i).symm) (s.product_comm g h e)

@[reassoc] theorem product_hom (g h : G) {l : G} (e : g * h = l) (i : I) :
    (s.product g h e).hom.app (J i) ≫ (s.u l i).hom =
      (s.translate g).map (s.u h i).hom ≫ (s.u g i).hom := by
  unfold product
  rw [GeneratesByRetracts.extendIso_hom _ _ (s.product_comm g h e)]
  simp only [Iso.trans_hom, mapIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem left (g : G) (X : C) :
    s.unit.inv.app ((s.translate g).obj X) ≫ (s.product 1 g (one_mul g)).hom.app X = 𝟙 _ := by
  have t : whiskerLeft (s.translate g) s.unit.inv ≫ (s.product 1 g (one_mul g)).hom =
      𝟙 (s.translate g) := by
    apply s.dense.ext
    intro i
    apply (cancel_mono (s.u g i).hom).mp
    change (s.unit.inv.app ((s.translate g).obj (J i)) ≫ (s.product 1 g (one_mul g)).hom.app (J i)) ≫
      (s.u g i).hom = 𝟙 ((s.translate g).obj (J i)) ≫ (s.u g i).hom
    rw [Category.id_comp,
      Category.assoc, product_hom, ← s.unit.inv.naturality_assoc, ← unit_hom, Iso.inv_hom_id_app]
    simp
  exact NatTrans.congr_app t X

theorem right (g : G) (X : C) :
    (s.translate g).map (s.unit.inv.app X) ≫ (s.product g 1 (mul_one g)).hom.app X = 𝟙 _ := by
  have t : whiskerRight s.unit.inv (s.translate g) ≫ (s.product g 1 (mul_one g)).hom =
      𝟙 (s.translate g) := by
    apply s.dense.ext
    intro i
    apply (cancel_mono (s.u g i).hom).mp
    change ((s.translate g).map (s.unit.inv.app (J i)) ≫ (s.product g 1 (mul_one g)).hom.app (J i)) ≫
      (s.u g i).hom = 𝟙 ((s.translate g).obj (J i)) ≫ (s.u g i).hom
    rw [Category.id_comp,
      Category.assoc, product_hom, ← unit_hom, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
  exact NatTrans.congr_app t X

theorem assoc (a b c : G) {ab bc abc : G} (p : a*b = ab) (q : b*c = bc)
    (r : a*bc = abc) (t : ab*c = abc) (X : C) :
    (s.translate a).map ((s.product b c q).hom.app X) ≫ (s.product a bc r).hom.app X =
      (s.product a b p).hom.app ((s.translate c).obj X) ≫ (s.product ab c t).hom.app X := by
  have eq : whiskerRight (s.product b c q).hom (s.translate a) ≫ (s.product a bc r).hom =
      whiskerLeft (s.translate c) (s.product a b p).hom ≫ (s.product ab c t).hom := by
    apply s.dense.ext
    intro i
    apply (cancel_mono (s.u abc i).hom).mp
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, Category.assoc, product_hom]
    rw [← Functor.map_comp_assoc, product_hom, Functor.map_comp, Category.assoc,
      ← NatTrans.naturality_assoc, product_hom]
    rfl
  exact NatTrans.congr_app eq X

/-- The group polyad defined by these comparisons. -/
def polyad : Polyad (fun _ : SingleObj G => C) where
  F g := s.translate g
  unit _ := s.unit.inv
  mul g h _ e := (s.product g h e).hom
  left := s.left
  right := s.right
  assoc := s.assoc

theorem actionType : s.polyad.ActionType := by
  constructor
  · intro i X
    exact inferInstanceAs (IsIso (s.unit.inv.app X))
  · intro i j k g h l e X
    exact inferInstanceAs (IsIso ((s.product g h e).hom.app X))

/-- The coherent action on the idempotent complete category. -/
@[instance_reducible] def action : CategoricalGroupAction G C :=
  s.actionType.action

/-- The generators carry their prescribed equivariant structures. -/
def generator (i : I) : letI := s.action; EquivariantObject G C := by
  letI := s.action
  exact ⟨J i, fun g => s.u g i, fun g h => (s.product_hom g h rfl i).symm⟩

variable (k : Type*) [Semiring k] [Preadditive C] [Linear k C]

/-- Linearity on the generator hom spaces suffices for linearity everywhere. -/
theorem linear (g : G) (h : ∀ {i j} (f : J i ⟶ J j) (a : k), s.move g (a • f) = a • s.move g f) :
    (s.translate g).Linear k where
  map_smul {X Y} f a := by
    obtain ⟨i,⟨r⟩⟩ := s.dense X
    obtain ⟨j,⟨t⟩⟩ := s.dense Y
    apply (cancel_epi ((s.translate g).map r.r)).mp
    apply (cancel_mono ((s.translate g).map t.i)).mp
    apply (cancel_mono (s.u g j).hom).mp
    rw [Linear.comp_smul, Linear.smul_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, Linear.comp_smul, Linear.smul_comp, map_u,
      h, Linear.smul_comp, map_u, Linear.comp_smul]

end GeneratorAction
end CatLib
