/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:52:48 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.PairingAssociator
public import CatLib.TensorCategory.Reconstruction.Quasi.Bialgebra
public import CatLib.TensorCategory.Reconstruction.Quasi.Dual

/-! # Reconstructing a quasi-antipode (EGNO §5.13)

The chosen identification ξ determines the transposition S. Comparing the
transported evaluation and coevaluation with the perfect pairing defined by
ξ supplies α and β without requiring either element to be a unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [RightRigidCategory C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)

variable [FiniteAbelianCategory k C] (hJ : J.IsNormalized)

/-- The triple of Definition 5.13.2 associated to any choice of ξ on p. 112. -/
def quasiAntipodeOfIso (ξ : F ≅ quasiDual k F) :
    QuasiAntipode (quasiBialgebra k F J hJ) := by
  let := J.base.finite
  let p := quasiDualPairing k F ξ
  let S := quasiAntipode k F ξ
  have hp : ∀ {X Y : C} (f : X ⟶ Y), F.map (fᘁ) ▷ F.obj X ≫ (p X).evaluation' =
      F.obj (Yᘁ) ◁ F.map f ≫ (p Y).evaluation' := quasiDual_evaluation_naturality k F ξ
  have hS := quasiAntipode_evaluation k F ξ
  exact {
    S := S
    α := quasiAlpha k F J p hp
    β := quasiBeta k F J p hp
    eval_identity := quasi_eval_identity k F J p hp S hS
    coeval_identity := quasi_coeval_identity k F J p hp S hS
    triangle := quasi_triangle k F J p hp S hS hJ
    triangle_inv := quasi_triangle_inv k F J p hp S hS hJ }

variable [MonoidalPreadditive C] [RingCategory k C]

/-- EGNO 5.13.1. Uniqueness up to twisting supplies ξ using only EGNO left duals. -/
def reconstructedQuasiAntipode : QuasiAntipode (quasiBialgebra k F J hJ) :=
  quasiAntipodeOfIso k F J hJ (quasiDualIso k F J)

/-- With duals on both sides, the reconstructed antipode is bijective. -/
theorem isQuasiHopf [LeftRigidCategory C] : (quasiBialgebra k F J hJ).IsQuasiHopf := by
  let := quasiEnd_finiteDimensional k F J
  exact ⟨reconstructedQuasiAntipode k F J hJ, quasiAntipode_bijective k F (quasiDualIso k F J)⟩

end CatLib.FiberEnd
