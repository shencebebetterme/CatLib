/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:17:31 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Neutral
public import CatLib.FusionCategory.Grading.HomogeneousCancellation

/-! # Coefficients of homogeneous crossings

For an arbitrary target object, a comparison with the translated
source induces a family of crossings on each homogeneous component.
The two crossed hexagons calculate how the coefficients change under
a product of sources or a product of test objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory CategoricalGroupAction
open scoped Classical
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] [CategoricalGroupAction G C]
    [TensorGroupAction k G C] {γ : FusionGrading k C G} (B : CrossedBraiding γ)
    {g h : G} {X Y Z U V : C}
local notation "T" a:max => act C a

/-- Insert a coefficient in the output of a homogeneous crossing. -/
def withMap (hx : γ.component k C g X) (f : (T g).obj Y ⟶ Z) :
    X ⊗ Y ⟶ Z ⊗ X :=
  (B.cross hx Y).hom ≫ f ▷ X

@[reassoc] theorem withMap_left (hx : γ.component k C g X) (hu : γ.component k C g U)
    (a : X ⟶ U) (f : (T g).obj Y ⟶ Z) :
    a ▷ Y ≫ B.withMap hu f = B.withMap hx f ≫ Z ◁ a := by
  rw [withMap,withMap,B.naturality_left_assoc hx hu,whisker_exchange,Category.assoc]

@[reassoc] theorem withMap_right (hx : γ.component k C g X)
    (f : (T g).obj Y ⟶ Z) (a : U ⟶ Y) :
    X ◁ a ≫ B.withMap hx f = B.withMap hx ((T g).map a ≫ f) := by
  rw [withMap,withMap,B.naturality_right_assoc,comp_whiskerRight]

@[reassoc] theorem withMap_comp (hx : γ.component k C g X)
    (f : (T g).obj Y ⟶ Z) (a : Z ⟶ U) :
    B.withMap hx f ≫ a ▷ X = B.withMap hx (f ≫ a) := by
  rw [withMap,withMap,Category.assoc,comp_whiskerRight]

theorem withMap_tensor (hx : γ.component k C g X)
    (f : (T g).obj Y ⟶ U) (r : (T g).obj Z ⟶ V) :
    B.withMap hx f ▷ Z ≫ (α_ U X Z).hom ≫ U ◁ B.withMap hx r ≫ (α_ U V X).inv =
      (α_ X Y Z).hom ≫ B.withMap hx (δ (T g) Y Z ≫ (f ⊗ₘ r)) := by
  apply (cancel_mono (α_ U V X).hom).mp
  have e := associator_naturality f r (𝟙 X)
  simp only [tensorHom_id] at e
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,withMap,comp_whiskerRight]
  rw [e, B.hexagon_forward_assoc]
  simp only [tensorHom_def,whiskerLeft_comp]
  rw [whisker_exchange_assoc,associator_naturality_left_assoc]

theorem withMap_product (hx : γ.component k C g X) (hy : γ.component k C h Y)
    (f : (T h).obj Z ⟶ U) (r : (T g).obj U ⟶ V) :
    X ◁ B.withMap hy f ≫ (α_ X U Y).inv ≫ B.withMap hx r ▷ Y ≫ (α_ V X Y).hom =
      (α_ X Y Z).inv ≫ B.withMap (γ.tensor_support hx hy)
        ((mulIso C g h).inv.app Z ≫ (T g).map f ≫ r) := by
  apply (cancel_mono (α_ V X Y).inv).mp
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id,withMap,comp_whiskerRight]
  rw [associator_inv_naturality_left,associator_inv_naturality_left_assoc]
  erw [B.hexagon_reverse_assoc hx hy]
  simp only [whiskerLeft_comp,Category.assoc]
  rw [associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,
    B.naturality_right,comp_whiskerRight,Category.assoc]

theorem withMap_reindex (e : g = h) (hx : γ.component k C g X) (f : (T h).obj Y ⟶ Z) :
    B.withMap hx (eqToHom (congrArg (fun i => (T i).obj Y) e) ≫ f) =
      B.withMap (g := h) (X := X) (e ▸ hx) f := by
  subst h
  simp

theorem withMap_neutral (hx : γ.component k C g X) (hy : γ.component k C 1 Y)
    (hxy : γ.component k C g (X ⊗ Y)) (f : (T g).obj Z ⟶ V) :
    X ◁ (B.neutralIso hy Z).hom ≫ (α_ X Z Y).inv ≫ B.withMap hx f ▷ Y ≫ (α_ V X Y).hom =
      (α_ X Y Z).inv ≫ B.withMap hxy f := by
  rw [neutralIso,withIso_hom]
  have q := B.withMap_product hx hy ((oneIso G C).hom.app Z) f
  rw [map_oneIso,Category.assoc,Iso.inv_hom_id_app_assoc,
    B.withMap_reindex (mul_one g)] at q
  exact q

theorem withMap_ext (hf : γ.IsFaithful) {f r : (T g).obj Y ⟶ Z}
    (e : ∀ X (hx : γ.component k C g X), B.withMap hx f = B.withMap hx r) : f = r :=
  γ.cancel_component hf g fun X hx => (cancel_epi (B.cross hx Y).hom).mp (e X hx)

end CatLib.CrossedBraiding
