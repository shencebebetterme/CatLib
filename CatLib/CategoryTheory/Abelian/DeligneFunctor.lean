/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:16:29 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Deligne
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Deligne products of right exact linear functors

For the chosen abelian Deligne products, construct F ⊠ G and the comparison
on exterior products. In EGNO 4.6.1 the functors F and G are the extensions
of the two tensor bifunctors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u v

variable {k : Type*} [Field k]
  {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
  [Abelian C] [Abelian D] [Abelian A] [Abelian B]
  [Linear k C] [Linear k D] [Linear k A] [Linear k B]
  {P : Type*} [Category* P] [Abelian P] [Linear k P]
  {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear k Q]

/-- A natural isomorphism transports both right exactness and linearity. -/
theorem rightExactLinear_of_iso {F G : C ⥤ D} (h : rightExactLinear k C D F) (e : F ≅ G) :
    rightExactLinear k C D G :=
  have : PreservesFiniteColimits F := h.1
  have : F.Linear k := h.2
  ⟨preservesFiniteColimits_of_natIso e, Functor.linear_of_iso k e⟩

/-- Separate right exactness and linearity survive precomposition in both variables. -/
def RightExactBilinearFunctor.precompose (T : RightExactBilinearFunctor k A B Q)
    (F : RightExactLinearFunctor k C A) (G : RightExactLinearFunctor k D B) :
    RightExactBilinearFunctor k C D Q := by
  refine ⟨F.obj.prod G.obj ⋙ T.obj, ?_, ?_⟩
  · intro Y
    apply rightExactLinear_of_iso
      (rightExactLinear_comp k Q (F := F.obj) (G := Prod.sectL A (G.obj.obj Y) ⋙ T.obj)
        F.property (T.property.1 _))
    refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro X X' f
    change T.obj.map (F.obj.map f ×ₘ 𝟙 _) ≫ 𝟙 _ =
      𝟙 _ ≫ T.obj.map (F.obj.map f ×ₘ G.obj.map (𝟙 Y))
    rw [G.obj.map_id, Category.comp_id, Category.id_comp]
  · intro X
    apply rightExactLinear_of_iso
      (rightExactLinear_comp k Q (F := G.obj) (G := Prod.sectR (F.obj.obj X) B ⋙ T.obj)
        G.property (T.property.2 _))
    refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro Y Y' g
    change T.obj.map (𝟙 _ ×ₘ G.obj.map g) ≫ 𝟙 _ =
      𝟙 _ ≫ T.obj.map (F.obj.map (𝟙 X) ×ₘ G.obj.map g)
    rw [F.obj.map_id, Category.comp_id, Category.id_comp]

namespace DeligneTensorProduct

variable (S : DeligneTensorProduct.{v,u} k C D P)
  (T : DeligneTensorProduct k A B Q)
  (F : RightExactLinearFunctor k C A) (G : RightExactLinearFunctor k D B)

/-- The right exact linear functor F ⊠ G induced on the two Deligne products. -/
def mapFunctors : RightExactLinearFunctor k P Q :=
  S.lift (T.tensor.precompose F G)

/-- Its value on exterior products is naturally F(X) ⊠ G(Y). -/
def mapFunctorsIso :
    S.tensor.obj ⋙ (S.mapFunctors T F G).obj ≅ F.obj.prod G.obj ⋙ T.tensor.obj :=
  S.liftIso (T.tensor.precompose F G)

end DeligneTensorProduct
end CatLib
