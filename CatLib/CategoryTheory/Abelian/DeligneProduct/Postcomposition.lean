/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:18:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneProduct.ProductFunctor
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Postcomposition of a Deligne product by a linear equivalence -/

@[expose] public section
namespace CatLib.TensorCategory
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
universe v
variable {k : Type*} [Field k]
    {C D E H : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E] [Category.{v} H]
    [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
    [Preadditive E] [Linear k E] [Preadditive H] [Linear k H]

/-- A linear equivalence of targets transports both the tensor product
on morphism spaces and the finite decompositions into exterior pairs. -/
theorem IsDeligneProduct.postcomp {T : C × D ⥤ E} (h : IsDeligneProduct k T)
    (F : E ⥤ H) [F.IsEquivalence] [F.Additive] [F.Linear k] :
    IsDeligneProduct k (T ⋙ F) := by
  let := h.hasFiniteBiproducts
  refine ⟨?_, fun X X' Y Y' => ?_, fun Z => ?_⟩
  · let : HasFiniteProducts H :=
      ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence F.asEquivalence.inverse⟩
    exact HasFiniteBiproducts.of_hasFiniteProducts
  · obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
    refine ⟨e.trans (LinearEquiv.ofBijective (F.mapLinearMap k)
      ⟨F.map_injective, F.map_surjective⟩), fun f g => ?_⟩
    rw [LinearEquiv.trans_apply, he]
    rfl
  · obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨i⟩⟩ := h.exists_biproduct (F.objPreimage Z)
    exact ⟨n, X, Y, F.mapBicone b, ⟨isBilimitOfPreserves F hb⟩,
      ⟨F.mapIso i ≪≫ F.objObjPreimageIso Z⟩⟩

end CatLib.TensorCategory
