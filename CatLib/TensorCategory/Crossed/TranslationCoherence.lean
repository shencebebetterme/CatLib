/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:58:58 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.NeutralComparison
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Coherence of the recovered translation

Each coherence law can be checked after crossing with homogeneous test
objects. The two hexagons give the tensor and action compatibilities.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    {γ : FusionGrading k C G} (B : CrossedBraiding γ)
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {τ : FusionGrading k D G} (A : CrossedBraiding τ)
    (e : γ.GradedEquivalence τ)
local notation "F" => e.equiv.functor
local notation "T" a:max => act C a
local notation "S" a:max => act D a

namespace PreservesNeutral
variable {B A e} (p : B.PreservesNeutral A e) (hf : γ.IsFaithful) (ht : τ.IsFaithful)

theorem translation_one (X : C) :
    (oneIso G D).hom.app ((F).obj X) =
      (p.translation hf ht 1).hom.app X ≫ (F).map ((oneIso G C).hom.app X) := by
  apply withMap_ext_image (e := e) (A := A) ht
  intro M m
  erw [← A.withMap_comp,p.translation_app hf ht 1 X m,← mapPair_post]
  have w := (p M m X).symm
  rw [neutralIso,neutralIso,withIso_hom,withIso_hom] at w
  exact w

omit [CategoricalGroupAction G D] [TensorGroupAction k G D] in
private theorem map_tensor {g : G} {M : C} (m : γ.component k C g M) (X Y : C) :
    (α_ ((F).obj M) ((F).obj X) ((F).obj Y)).hom ≫ (F).obj M ◁ μ F X Y ≫
        mapPair F (B.cross m (X ⊗ Y)).hom =
      mapPair F (B.cross m X).hom ▷ (F).obj Y ≫ (α_ _ _ _).hom ≫
        (F).obj ((T g).obj X) ◁ mapPair F (B.cross m Y).hom ≫ (α_ _ _ _).inv ≫
        μ ((T g) ⋙ F) X Y ▷ (F).obj M := by
  have q := B.withMap_tensor m (𝟙 ((T g).obj X)) (𝟙 ((T g).obj Y))
  simp only [withMap,id_whiskerRight,Category.comp_id,tensorHom_id] at q
  have w := mapPair_tensor F _ _ _ q
  rw [mapPair_post] at w
  apply (cancel_mono ((F).map (δ (T g) X Y) ▷ (F).obj M)).mp
  simp only [Category.assoc,comp_μ,← comp_whiskerRight,← Functor.map_comp,μ_δ]
  erw [(F).map_id,
    Category.comp_id]
  exact w.symm

theorem translation_monoidal (g : G) : (p.translation hf ht g).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro X Y
  let i := (p.translation hf ht g).hom
  apply (cancel_epi (δ (S g) ((F).obj X) ((F).obj Y))).mp
  rw [comp_μ F (S g),Category.assoc,δ_μ_assoc]
  apply withMap_ext_image (e := e) (A := A) ht
  intro M m
  apply (cancel_epi (α_ ((F).obj M) ((F).obj X) ((F).obj Y)).hom).mp
  erw [← A.withMap_right,p.translation_app hf ht g (X ⊗ Y) m,map_tensor (e := e) m,
    ← p.translation_app hf ht g X m,← p.translation_app hf ht g Y m,
    reassoc_of% A.withMap_tensor (e.preserves _ _ m) (i.app X) (i.app Y),
    A.withMap_comp,Category.assoc]

theorem translation_mul (g h : G) (X : C) :
    (p.translation hf ht (g*h)).hom.app X ≫ (F).map ((mulIso C g h).inv.app X) =
      (mulIso D g h).inv.app ((F).obj X) ≫ (S g).map ((p.translation hf ht h).hom.app X) ≫
        (p.translation hf ht g).hom.app ((T h).obj X) := by
  apply cancel_image (e := e) ht g
  intro M m
  apply cancel_image (e := e) ht h
  intro N n
  let a := e.preserves _ _ m
  let b := e.preserves _ _ n
  let ab := τ.tensor_support a b
  apply (cancel_mono (α_ _ ((F).obj M) ((F).obj N)).hom).mp
  rw [associator_naturality_left,associator_naturality_left]
  rw [cancel_epi]
  apply (cancel_epi (A.cross ab ((F).obj X)).hom).mp
  apply (cancel_epi (α_ ((F).obj M) ((F).obj N) ((F).obj X)).inv).mp
  change (α_ _ _ _).inv ≫ A.withMap ab _ = (α_ _ _ _).inv ≫ A.withMap ab _
  rw [← A.withMap_product a b,p.translation_app hf ht h X n,
    p.translation_app hf ht g ((T h).obj X) m]
  apply (cancel_mono ((F).obj ((T g).obj ((T h).obj X)) ◁ μ F M N)).mp
  erw [Category.assoc,← A.withMap_left ab (e.preserves _ _ (γ.tensor_support m n)),
    ← A.withMap_comp,p.translation_app hf ht (g*h) X (γ.tensor_support m n),← mapPair_post]
  have w := B.withMap_product m n (𝟙 ((T h).obj X)) (𝟙 ((T g).obj ((T h).obj X)))
  simp only [withMap,id_whiskerRight,Category.comp_id] at w
  erw [(T g).map_id,Category.comp_id] at w
  simpa only [Category.assoc,Functor.comp_obj] using ((mapPair_product F _ _ _).mp w).symm

end PreservesNeutral
end CatLib.CrossedBraiding
