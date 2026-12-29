/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:13:02 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardNerveProducts
public import CatLib.FusionCategory.Grading.PicardNerveMultiplication

/-! # Restriction of the universal products to an action
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

open CategoricalGroup.NerveFrame
variable (nd : IsMugerNondegenerate C) {B : Type*} [Category* B] [MonoidalCategory B]
    (F : B ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    {H : Type*} [Group H] (D : Discrete H ⥤ B) [D.Monoidal]
    {G : Type u} [Group G] (ι : G →* H)

local notation "P" => nerveProducts nd F
local notation "J" => Discrete.monoidalFunctor ι

theorem nerveProducts_one :
    (P).piece (D.obj (Discrete.mk 1)) = FiniteSemisimpleBimoduleCategory.regular k C := by
  let := monoidal k C nd
  exact normalizedPiece_regular (sector_one_cls.{u,u+1} nd (D ⋙ F))

/-- The same family of sector equivalences identifies the products
on every triangle of the restricted action, including the unit. -/
theorem isSectorMultiplication_nerve :
    letI := monoidal k C nd
    IsSectorMultiplication nd (D ⋙ F) ι
      ((P).multiplication ((J) ⋙ D) (nerveProducts_one nd F ((J) ⋙ D))) := by
  let := monoidal k C nd
  let R (a : H) := normalizedPieceEquiv (F.obj (D.obj (Discrete.mk a)))
  have h {a b t : H} (e : t = a*b) :
      ((P).pairing (actionTriangle D e.symm)).IsProductMap
        (sectorTensorTo.{u,u+1} nd (D ⋙ F) e) (R a) (R b) (R t) := by
    subst t
    rw [actionTriangle_id]
    exact normalizedTriangle_map nd _ _ _ _
  refine ⟨fun a => R (ι a),?_⟩
  intro a b
  dsimp only [multiplication]
  rw [actionTriangle_id]
  exact h (map_mul ι a b)

end CatLib.PicardModule
