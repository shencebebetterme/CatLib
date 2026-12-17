/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:56:17 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalAlgebraCoordinates
public import CatLib.TensorCategory.Module.CanonicalAlgebraDeligne
public import CatLib.FusionCategory.Sphericalization.CanonicalFourthDual

/-! # The fourth-dual coordinates of the canonical algebra (EGNO 7.21.5)

On the diagonal summand Xᘁ ⊠ X, split a morphism into the two double
duals by a choice of φ on Xᘁ. The second factor is computed in the
reversed tensor category. The product of the two traces determines the
component uniquely, independently of this choice of φ.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false


open FusionCenter Limits MonoidalOpposite
open scoped CategoryTheory.Prod
attribute [local instance 2000] RightRigidCategory.rightDual
attribute [local instance] FusionCategory.reverseTensor FiniteAbelianCategory.finite_simples Fintype.ofFinite

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C E : Type (u+1)}
  [Category.{u} C] [Category.{u} E] [FusionCategory k C] [FusionCategory k E]
  (P : DeligneTensorProduct.{u,u+1} k C Cᴹᵒᵖ E) [hJ : P.tensor.obj.Monoidal]

local notation "L" => Prod.sectL C (𝟙_ Cᴹᵒᵖ) ⋙ P.tensor.obj
local notation "R" => Prod.sectR (𝟙_ C) Cᴹᵒᵖ ⋙ P.tensor.obj
local notation "DD" => doubleDual C
variable (i : SimpleClass C)
local notation "Y" => (i.repᘁ : C)
local notation "W" => Functor.obj L (i.repᘁ) ⊗ Functor.obj R (mop i.rep)

/-- View the chosen right dual as the first member of an ambidextrous pair. -/
def diagonalPairings (s : i.rep ≅ (DD).obj i.rep) : Pairings (Y) :=
  ⟨i.rep, reversePairing s, HasRightDual.exact (X := i.rep)⟩

/-- A fourth-dual map on the first label expressed as a morphism on the
diagonal summand. The auxiliary φ distributes its two factors. -/
def fourthCoordinate (s : i.rep ≅ (DD).obj i.rep)
    (φ : (Y) ≅ (DD).obj (Y)) (v : (Y) ≅ (DD).obj ((DD).obj (Y))) :
    (W) ⟶ (doubleDual E).obj (W) := by
  let p := diagonalPairings k i s
  exact (mapLift k L p φ.hom ⊗ₘ
    mapLift k R (oppositePairings k p) (oppositeLift k p (v.hom ≫ (DD).map φ.inv))) ≫
    (doubleDualTensor _ _).hom

/-- Taking its trace multiplies the two left traces in (7.21.5). -/
theorem fourthCoordinate_trace (s : i.rep ≅ (DD).obj i.rep)
    (φ : (Y) ≅ (DD).obj (Y)) (v : (Y) ≅ (DD).obj ((DD).obj (Y))) :
    quantumDimension k (fourthCoordinate k P i s φ v) = quantumDimension k φ.hom *
      quantumDimension k (v.hom ≫ (DD).map φ.inv) := by
  let := simple_rightDual k i.rep
  let : Simple (mop i.rep) := simple_obj (mopEquiv C).functor i.rep
  let : (L).Additive := P.tensor.additiveLeft _
  let : (R).Additive := P.tensor.additiveRight _
  let : (L).Linear k := (P.tensor.property.1 _).2
  let : (R).Linear k := (P.tensor.property.2 _).2
  let p := diagonalPairings k i s
  let : Simple (mop p.dual) := inferInstanceAs (Simple (mop i.rep))
  unfold fourthCoordinate
  rw [quantumDimension_tensor, mapLift_trace, mapLift_trace, oppositeLift_trace]

variable [MonoidalLeftAction E C] [LinearModuleCategory E C k] {A : E}
  (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (α : RightModules.dualRegular (endAlgebra h).X ≅ RightModules.regular (endAlgebra h).X)
  (e : ∀ X : C, P.tensor.obj.obj (X, 𝟙_ Cᴹᵒᵖ) ⊙ₗ (𝟙_ C) ≅ X)
  (f : ∀ X : C, P.tensor.obj.obj (𝟙_ C, mop X) ⊙ₗ (𝟙_ C) ≅ X)

include e f in
/-- EGNO 7.21.5 in fourth-dual coordinates. A candidate is the canonical
component exactly when it has the prescribed product of traces. -/
theorem fourthCoordinate_iff (s : i.rep ≅ (DD).obj i.rep)
    (φ : (Y) ≅ (DD).obj (Y)) (v : (Y) ≅ (DD).obj ((DD).obj (Y)))
    (a : (W) ⟶ A) (b : A ⟶ (W)) (split : a ≫ b = 𝟙 _) :
    a ≫ (comparison k h α).hom ≫ (doubleDual E).map b = fourthCoordinate k P i s φ v ↔
      quantumDimension k φ.hom * quantumDimension k (v.hom ≫ (DD).map φ.inv) =
      squaredNormOfIso k s := by
  let := simple_rightDual k i.rep
  let : Simple (W) := Simple.of_iso (diagonalLabelIso k P (mopEquiv C) i i).symm
  rw [← fourthCoordinate_trace k P i s φ v,
    ← exterior_component k P (mopEquiv C) h α e f i s a b split]
  exact ⟨fun eq => congrArg (quantumDimension k) eq.symm, fun eq =>
    trace_injective k (simpleLift k (W)) eq.symm⟩

include e f in
/-- The unique fourth-dual component that gives the canonical algebra map
is the trace-characterized fourth-dual isomorphism of the original category. -/
theorem fourthCoordinate_eq_iff (s : i.rep ≅ (DD).obj i.rep)
    (φ : (Y) ≅ (DD).obj (Y)) (v : (Y) ≅ (DD).obj ((DD).obj (Y)))
    (a : (W) ⟶ A) (b : A ⟶ (W)) (split : a ≫ b = 𝟙 _) :
    a ≫ (comparison k h α).hom ≫ (doubleDual E).map b = fourthCoordinate k P i s φ v ↔
      v.hom = (canonicalFourthDual (C := C) k).hom.app (Y) := by
  let := simple_rightDual k i.rep
  have norm : squaredNormOfIso k s = squaredNormOfIso k φ :=
    (pairingNorm_reverse k s).symm.trans ((pairingNorm_swap k _ _).trans (pairingNorm_eq k _ _ φ))
  rw [fourthCoordinate_iff k P i h α e f s φ v a b split, norm, canonicalFourthDual_app_iff k φ v]

end CatLib.CanonicalAlgebra
