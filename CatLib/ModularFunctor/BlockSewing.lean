/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:34:29 +08:00
-/
module

public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.CategoryTheory.Semisimple.CompositionSewing
public import CatLib.CategoryTheory.Linear.ImageBiproduct
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Sewing algebraic surface blocks

For a separating cut, tensor adjunction changes the two blocks into
composable maps through a simple object. Composition sewing gives the
isomorphism, and its restriction to a channel contracts the two boundary
labels by evaluation. For a nonseparating cut, gluing is the inclusion
into a summand of the handle. Both constructions allow an arbitrary
tensor word of spectator labels, including handles.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor

open CategoryTheory MonoidalCategory Limits
open scoped Classical TensorProduct DirectSum
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]

local notation "L" => SimpleClass C
local notation "J" => Fin (Fintype.card L)
local notation "H" => handleObject (C := C) k
local notation "P" => handleSummand (C := C) k

/-- Cut the handle in any additive context. The incoming object can
carry arbitrary labels and the functor can tensor with other handles. -/
def cutHandle (U : C) (F : C ⥤ C) [F.Additive] :
    (U ⟶ F.obj H) ≃ₗ[k] ⨁ j : J, (U ⟶ F.obj (P j)) :=
  homToImageBiproduct k F (P) U ≪≫ₗ (DirectSum.linearEquivFunOnFintype k _ _).symm

theorem cutHandle_project (U : C) (F : C ⥤ C) [F.Additive] (f : U ⟶ F.obj H) (j : J) :
    cutHandle k U F f j = f ≫ F.map (biproduct.π (P) j) :=
  homToImageBiproduct_apply k F (P) U f j

theorem sewHandle_single (U : C) (F : C ⥤ C) [F.Additive] (j : J) (f : U ⟶ F.obj (P j)) :
    (cutHandle k U F).symm (DirectSum.lof k _ _ j f) = f ≫ F.map (biproduct.ι (P) j) := by
  apply (cutHandle k U F).injective
  rw [LinearEquiv.apply_symm_apply, cutHandle, LinearEquiv.trans_apply]
  apply (DirectSum.linearEquivFunOnFintype k _ _).injective
  rw [DirectSum.linearEquivFunOnFintype_lof, LinearEquiv.apply_symm_apply]
  funext i
  erw [homToImageBiproduct_apply, Category.assoc, ← F.map_comp]
  by_cases h : j = i
  · subst i
    simp
  · simp [h, Ne.symm h]

/-- Sewing is natural under changes of all labels away from the seam. -/
theorem sewHandle_natural {U U' : C} {F G : C ⥤ C} [F.Additive] [G.Additive]
    (a : U' ⟶ U) (b : F ⟶ G) (j : J) (f : U ⟶ F.obj (P j)) :
    (cutHandle k U' G).symm (DirectSum.lof k _ _ j (a ≫ f ≫ b.app (P j))) =
      a ≫ (cutHandle k U F).symm (DirectSum.lof k _ _ j f) ≫ b.app H := by
  erw [sewHandle_single, sewHandle_single, Category.assoc, Category.assoc, Category.assoc,
    b.naturality]

/-- The two possible orders of cutting a pair of handles give the same
matrix of components, including in the presence of incoming labels. -/
theorem cutHandle_commute (U : C) (x : U ⟶ H ⊗ H) (i j : J) :
    cutHandle k U (tensorLeft (P i)) (cutHandle k U (tensorRight H) x i) j =
      cutHandle k U (tensorRight (P j)) (cutHandle k U (tensorLeft H) x j) i := by
  simp only [cutHandle_project, Category.assoc]
  exact congrArg (x ≫ ·) (whisker_exchange (biproduct.π (P) i) (biproduct.π (P) j)).symm

variable [IsAlgClosed k]

/-- Open the last outgoing dual leg to obtain an incoming label. -/
def openLast (X A : C) :
    (𝟙_ C ⟶ X ⊗ (Aᘁ : C)) ≃ₗ[k] (A ⟶ X) :=
  (tensorRightHomLinearEquiv k (𝟙_ C) A (Aᘁ : C) X).symm ≪≫ₗ
    Linear.homCongr k (λ_ A) (Iso.refl X)

/-- The channel of a separating cut in boundary order. -/
abbrev separatingChannel (X Y : C) (i : L) :=
  (𝟙_ C ⟶ X ⊗ (i.repᘁ : C)) ⊗[k] (𝟙_ C ⟶ i.rep ⊗ Y)

/-- The two remaining words may contain any number of other handles
and nonsimple boundary labels. The seam is summed over simple labels. -/
def sewSeparating (X Y : C) :
    (⨁ i : L, separatingChannel k X Y i) ≃ₗ[k] (𝟙_ C ⟶ X ⊗ Y) :=
  DirectSum.congrLinearEquiv (fun i : L =>
    TensorProduct.comm k _ _ ≪≫ₗ TensorProduct.congr
      (tensorRightHomLinearEquiv k (𝟙_ C) (ᘁY : C) Y i.rep).symm (openLast k X i.rep)) ≪≫ₗ
  Semisimple.compositionSewEquiv k (fun i => finrank_endomorphism_simple_eq_one k i.rep)
    (𝟙_ C ⊗ (ᘁY : C)) X (IsMultifusionCategory.semisimple k X) ≪≫ₗ
  tensorRightHomLinearEquiv k (𝟙_ C) (ᘁY : C) Y X

/-- On a pure channel the forward map contracts the right dual with
its matching label, leaving the spectator word on the right unchanged. -/
theorem sewSeparating_single {X Y : C} (i : L)
    (x : 𝟙_ C ⟶ X ⊗ (i.repᘁ : C)) (y : 𝟙_ C ⟶ i.rep ⊗ Y) :
    sewSeparating k X Y (DirectSum.lof k _ _ i (x ⊗ₜ[k] y)) =
      y ≫ openLast k X i.rep x ▷ Y := by
  simp only [sewSeparating, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.congr_tmul]
  change tensorRightHomLinearEquiv k _ _ _ _
    (Semisimple.compositionSew k _ _ (DirectSum.lof k _ _ i _)) = _
  rw [Semisimple.compositionSew_single]
  exact (tensorRightHomEquiv_naturality _ _).trans
    (congrArg (· ≫ openLast k X i.rep x ▷ Y)
      ((tensorRightHomLinearEquiv k (𝟙_ C) (ᘁY : C) Y i.rep).apply_symm_apply y))

/-- The separating factorization formula with its sewing map constructed. -/
theorem separating_finrank (X Y : C) :
    Module.finrank k (𝟙_ C ⟶ X ⊗ Y) =
      ∑ i : L, Module.finrank k (𝟙_ C ⟶ X ⊗ (i.repᘁ : C)) *
        Module.finrank k (𝟙_ C ⟶ i.rep ⊗ Y) :=
  sewing_finrank (fun i : L => 𝟙_ C ⟶ X ⊗ (i.repᘁ : C))
    (fun i : L => 𝟙_ C ⟶ i.rep ⊗ Y) (sewSeparating k X Y)

end CatLib.ModularFunctor
