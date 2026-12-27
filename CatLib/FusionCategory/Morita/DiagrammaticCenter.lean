/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:20:13 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneProduct.Postcomposition
public import CatLib.FusionCategory.Center.Unreverse
public import CatLib.FusionCategory.Morita.BimoduleCentralComparison
public import CatLib.FusionCategory.Morita.BimoduleEnveloping

/-! # Closedness for diagrammatic composition of bimodule endofunctors

For diagrammatic composition, the reversed braiding belongs to the right
factor. The interchange of the two actions identifies the resulting
central functor with left translation followed by right translation.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open TensorCategory FusionCenter CenterOpposite MonoidallyIsomorphic
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] linearModule rightAdd oppositeEnd_monoidalPreadditive
  oppositeEnd_monoidalLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u v w
variable {k : Type*} [Field k] {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [MultifusionCategory k C] [MultifusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory.{w,w} k C D)

local notation "B" => BimoduleFunctor C D M.carrier M.carrier

/-- The canonical central pair for the tensor product `F ⊗ G = G ∘ F`. -/
def diagrammaticPair : Center C × Center D ⥤ Center B :=
  M.centerPair ⋙ unreverse B

instance : M.diagrammaticPair.Monoidal := by unfold diagrammaticPair; infer_instance

/-- The interchange identifies the displayed action with `(Z · m) · W`. -/
def diagrammaticPair_obj (Z : Center C) (W : Center D) (m : M.carrier) :
    (M.diagrammaticPair.obj (Z,W)).1.toFunctor.obj m ≅ (Z.1 ⊙ₗ m) ⊙ᵣ W.1 :=
  Functor.LeftLinear.μₗIso (MonoidalRightAction.actionRight M.carrier W.1) Z.1 m

theorem diagrammaticPair_braided : letI := reverseBraiding (Center D)
                                   IsProdBraided M.diagrammaticPair := by
  let h :
      letI := reverseBraiding (Center D)
      letI := productBraiding (Center C) (Center D)
      letI := reverseBraiding (Center Bᴹᵒᵖ)
      M.centerPair.Braided := by
    letI := reverseBraiding (Center C)
    letI := productBraiding (Center C) (Center D)
    letI : M.centerPair.Braided := M.centerPair_braided.braided
    exact PositiveAction.reverseBoth M.centerPair
  let := reverseBraiding (Center D)
  let := productBraiding (Center C) (Center D)
  let := reverseBraiding (Center Bᴹᵒᵖ)
  let : M.centerPair.Braided := h
  let := unreverseBraided B
  let : M.diagrammaticPair.Braided := by unfold diagrammaticPair; infer_instance
  exact fun X X' Y Y' => Functor.LaxBraided.braided (F := M.diagrammaticPair) (X,Y) (X',Y')

variable {M} {N : FiniteSemisimpleBimoduleCategory.{w,w} k C D}

/-- The equivalence on endofunctors is conjugation by the given bimodule equivalence. -/
theorem diagrammaticPair_compare (T : BimoduleFunctor C D M.carrier N.carrier)
    [T.toFunctor.IsEquivalence] :
    MonoidallyIsomorphic N.diagrammaticPair
      (M.diagrammaticPair ⋙ mapEquivalence T.conjugation.functor) := by
  exact ((centerPair_compare T).whiskerRight _).trans <| (assoc _ _ _).trans <|
    ((unreverse_naturality T.conjugation).whiskerLeft M.centerPair).trans (assoc _ _ _).symm

variable (M) [IsAlgClosed k] [CharZero k]

local instance end_monoidalPreadditive : MonoidalPreadditive B :=
  M.multifusion_end.additive

local instance end_monoidalLinear : MonoidalLinear k B := by
  let := M.multifusion_end
  exact AdmitsMultitensor.monoidalLinear

/-- The center of the category of bimodule endofunctors, in diagrammatic
order, is the product of the left center with the reverse right center. -/
theorem diagrammaticPair_closed
    (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (s : M.carrier) (nz : ¬ IsZero s) : IsDeligneProduct k M.diagrammaticPair := by
  exact (M.centerPair_closed hc hd s nz).postcomp (unreverse B)

end CatLib.FiniteSemisimpleBimoduleCategory
