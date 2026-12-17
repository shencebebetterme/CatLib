/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:54:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.HopfBimoduleProduct
public import CatLib.TensorCategory.Module.HopfBimodule
public import CatLib.CategoryTheory.Abelian.DeligneGenerator
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator

/-! # Exactness of the regular enveloping action

A pure projective pair acts on an object by tensoring it between the two
projectives. The exterior square of a projective generator generates all
projectives of the enveloping category by finite sums and retracts.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

universe u v w l
variable {k : Type l} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k E] [MonoidalLeftAction E C]
  [LinearModuleCategory E C k] (T : DeligneTensorProduct.{v,max (v+1) l} k C C E)
local notation "J" => ObjectProperty.FullSubcategory.obj (DeligneTensorProduct.tensor T)
variable (e : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ tensor C)
  (m : T.tensor.obj.prod T.tensor.obj ⋙ tensor E ≅ envelopingProduct C ⋙ T.tensor.obj)

include e m in
/-- A pure exterior pair acts by left and right multiplication. -/
def exteriorActionIso (X Y V : C) : (J).obj (X, Y) ⊙ₗ V ≅ (X ⊗ V) ⊗ Y := by
  let B := (J).obj (X, Y)
  let V' := (J).obj (V, 𝟙_ C)
  let s : V' ⊙ₗ (𝟙_ C) ≅ V := (leftSection (k := k) (J) e).app V
  let p : B ⊗ V' ≅ (J).obj (X ⊗ V, (𝟙_ C) ⊗ Y) := m.app ((X, Y), (V, 𝟙_ C))
  let q : (J).obj (X ⊗ V, (𝟙_ C) ⊗ Y) ⊙ₗ (𝟙_ C) ≅ (X ⊗ V) ⊗ ((𝟙_ C) ⊗ Y) :=
    e.app (X ⊗ V, (𝟙_ C) ⊗ Y)
  exact (actionLeft C B).mapIso s.symm ≪≫ (αₗ B V' (𝟙_ C)).symm ≪≫
    (actionRight E (𝟙_ C)).mapIso p ≪≫ q ≪≫ whiskerLeftIso (X ⊗ V) (λ_ Y)

include e m in
/-- The regular action of a monoidal Deligne product is exact as a module action. -/
theorem envelopingExactAction : IsExactModuleAction E C := by
  obtain ⟨G, pG, sG⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  intro P hp V
  let F := actionRight E V
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let Q := (J).obj (G, G)
  let _ : Projective (F.obj Q) :=
    Projective.of_iso (exteriorActionIso T e m G G V).symm (projective_tensor_left (G ⊗ V) G)
  obtain ⟨n, i, p, dec⟩ := T.projective_identity_sum G G sG sG P
  change Projective (F.obj P)
  constructor
  intro X Y f g eg
  refine ⟨∑ j, F.map (i j) ≫ Projective.factorThru (F.map (p j) ≫ f) g, ?_⟩
  rw [Preadditive.sum_comp]
  simp only [Category.assoc, Projective.factorThru_comp]
  simp only [← Category.assoc, ← Functor.map_comp, ← Preadditive.sum_comp]
  rw [← F.map_sum, dec, F.map_id, Category.id_comp]

end CatLib.HopfBimodule
