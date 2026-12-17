/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:36:11 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalEnvelopeSmall
public import CatLib.CategoryTheory.Linear.TensorLift
public import CatLib.FusionCategory.DeligneProduct

/-! # Linear tensor functors out of the matrix Deligne product

For the matrix model the extension of a separately linear tensor functor
on pairs works even when the target is locally small and merely additive.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Limits
universe u v
set_option backward.isDefEq.respectTransparency false

variable (k : Type u) [Field k] [IsAlgClosed k] {C B : Type (u+1)}
    [Category.{u} C] [Category.{u} B] [MultifusionCategory k C] [MultifusionCategory k B]
    {D : Type (u+1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [HasFiniteBiproducts D] [LocallySmall.{u} D]
    (F : C × B ⥤ D) [F.Monoidal]
    [∀ Y, (Prod.sectL C Y ⋙ F).Additive] [∀ Y, (Prod.sectL C Y ⋙ F).Linear k]
    [∀ X, (Prod.sectR X B ⋙ F).Additive] [∀ X, (Prod.sectR X B ⋙ F).Linear k]
attribute [local instance] multifusionProductCategory

/-- A separately linear strong monoidal functor on pure pairs extends to
the multifusion Deligne product, with a monoidal comparison on pairs. -/
theorem exists_monoidal_of_pairs :
    ∃ (G : FusionProduct k C B ⥤ D) (_ : G.Additive) (_ : G.Linear k) (_ : G.Monoidal)
        (i : (ofMultifusionMatrix k C B).tensor.obj ⋙ G ≅ F), i.hom.IsMonoidal := by
  let X := LinearTensorProduct.exterior k C B
  let M := Mat_.embedding (LinearTensorProduct k C B)
  let L := LinearTensorProduct.lift k F
  let a := LinearTensorProduct.exteriorLiftIso k F
  let : a.hom.IsMonoidal := by
    constructor
    · change (ε L ≫ L.map (𝟙 _)) ≫ 𝟙 _ = ε F
      rw [L.map_id, Category.comp_id, Category.comp_id]
      rfl
    · intro p q
      change (μ L (X.obj p) (X.obj q) ≫ L.map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F p q
      rw [L.map_id, Category.comp_id, Category.comp_id, id_tensorHom_id, Category.id_comp]
      rfl
  obtain ⟨G, _, _, _, b, hb⟩ := AdditiveEnvelope.exists_linear_monoidal_extension k L
  let : b.hom.IsMonoidal := hb
  let t : (ofMultifusionMatrix k C B).tensor.obj ≅ X ⋙ M := ofMultifusionExteriorIso k C B
  let : t.hom.IsMonoidal := inferInstanceAs (ofMultifusionExteriorIso k C B).symm.inv.IsMonoidal
  let : (Functor.whiskerRight t.hom G).IsMonoidal := inferInstance
  let : (Functor.whiskerLeft X b.hom).IsMonoidal := inferInstance
  let : (Functor.associator X M G).hom.IsMonoidal := inferInstance
  let : (Functor.whiskerLeft X b.hom ≫ a.hom).IsMonoidal := NatTrans.IsMonoidal.comp _ _
  let : ((Functor.associator X M G).hom ≫ Functor.whiskerLeft X b.hom ≫ a.hom).IsMonoidal :=
    NatTrans.IsMonoidal.comp _ _
  let w := Functor.isoWhiskerRight t G ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft X b ≪≫ a
  exact ⟨G,inferInstance,inferInstance,inferInstance,w,
    NatTrans.IsMonoidal.comp (Functor.whiskerRight t.hom G)
      ((Functor.associator X M G).hom ≫ Functor.whiskerLeft X b.hom ≫ a.hom)⟩

end CatLib.DeligneTensorProduct
