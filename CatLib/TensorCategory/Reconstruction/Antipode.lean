/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:31:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! # Transposition on the endomorphism algebra (EGNO §5.3)

EGNO's left dual `X*` is Mathlib's `Xᘁ`, with coevaluation into `X ⊗ Xᘁ`.
Transporting this exact pairing along the separable Frobenius functor lets us
transpose an endomorphism on `F(Xᘁ)` directly to one on `F(X)`. No choice of a
basis, second duality, or finiteness of the source is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

universe w

section Pairing
variable {D : Type*} [Category* D] [MonoidalCategory D] {U V W : D}

/-- Evaluation detects maps into the first member of an exact pairing. -/
theorem eq_of_evaluation (p : ExactPairing V W) {f g : U ⟶ V}
    (h : W ◁ f ≫ p.evaluation' = W ◁ g ≫ p.evaluation') : f = g := by
  let : HasLeftDual W := ⟨V⟩
  apply (cancel_mono (ρ_ V).inv).mp
  change W ◁ f ≫ ε_ (ᘁW : D) W = W ◁ g ≫ ε_ (ᘁW : D) W at h
  simpa only [tensorLeftHomEquiv_whiskerLeft_comp_evaluation] using!
    congrArg (tensorLeftHomEquiv U (ᘁW) W (𝟙_ D)) h

/-- Coevaluation detects maps out of the first member of an exact pairing. -/
theorem eq_of_coevaluation (p : ExactPairing V W) {f g : V ⟶ U}
    (h : p.coevaluation' ≫ f ▷ W = p.coevaluation' ≫ g ▷ W) : f = g := by
  apply (cancel_epi (λ_ V).hom).mp
  change η_ V W ≫ f ▷ W = η_ V W ≫ g ▷ W at h
  simpa only [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight] using!
    congrArg (tensorRightHomEquiv (𝟙_ D) V W U).symm h

end Pairing

variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k) [F.LaxMonoidal] [F.OplaxMonoidal] [IsSeparableFrobenius F]
    [RightRigidCategory C]

/-- The component of the antipode at `X` is the transpose of the component at
`Xᘁ`, taken with respect to the transported pairing. -/
def antipodeComponent (X : C) : End F →ₗ[k] (F.obj X ⟶ F.obj X) := by
  let : HasLeftDual (F.obj (Xᘁ)) :=
    { leftDual := F.obj X, exact := mapExactPairing F X (Xᘁ) }
  exact {
    toFun := fun a => leftAdjointMate (a.asHom.app (Xᘁ))
    map_add' := fun a b => by
      change leftAdjointMate (a.asHom.app (Xᘁ) + b.asHom.app (Xᘁ)) = _
      simp [leftAdjointMate]
    map_smul' := fun r a => by
      change leftAdjointMate (r • a.asHom.app (Xᘁ)) = _
      simp [leftAdjointMate] }

private theorem component_evaluation (X : C) (a : End F) :
    F.obj (Xᘁ) ◁ antipodeComponent k F X a ≫ (mapExactPairing F X (Xᘁ)).evaluation' =
      a.asHom.app (Xᘁ) ▷ F.obj X ≫ (mapExactPairing F X (Xᘁ)).evaluation' := by
  let : HasLeftDual (F.obj (Xᘁ)) :=
    { leftDual := F.obj X, exact := mapExactPairing F X (Xᘁ) }
  exact leftAdjointMate_comp_evaluation (a.asHom.app (Xᘁ))

/-- Dinaturality of the transported evaluation. -/
theorem map_evaluation_naturality {X Y : C} (f : X ⟶ Y) :
    F.map (fᘁ) ▷ F.obj X ≫ (mapExactPairing F X (Xᘁ)).evaluation' =
      F.obj (Yᘁ) ◁ F.map f ≫ (mapExactPairing F Y (Yᘁ)).evaluation' := by
  change F.map (fᘁ) ▷ F.obj X ≫ μ F _ _ ≫ F.map (ε_ X (Xᘁ)) ≫ η F =
    F.obj (Yᘁ) ◁ F.map f ≫ μ F _ _ ≫ F.map (ε_ Y (Yᘁ)) ≫ η F
  rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc,
    rightAdjointMate_comp_evaluation]

theorem antipodeComponent_naturality {X Y : C} (f : X ⟶ Y) (a : End F) :
    F.map f ≫ antipodeComponent k F Y a = antipodeComponent k F X a ≫ F.map f := by
  apply eq_of_evaluation (mapExactPairing F Y (Yᘁ))
  rw [whiskerLeft_comp, Category.assoc, component_evaluation, whisker_exchange_assoc,
    ← map_evaluation_naturality, whiskerLeft_comp, Category.assoc, ← map_evaluation_naturality,
    whisker_exchange_assoc, component_evaluation, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, a.asHom.naturality]

/-- EGNO §5.3, the linear map `S(a)ₓ = (a_{X*})*` on natural endomorphisms. -/
def antipode : End F →ₗ[k] End F where
  toFun a := ⟨{ app := fun X => antipodeComponent k F X a
                naturality := fun _ _ f => antipodeComponent_naturality k F f a }⟩
  map_add' a b := End.ext (NatTrans.ext (funext fun X => map_add (antipodeComponent k F X) a b))
  map_smul' r a := End.ext (NatTrans.ext (funext fun X => map_smul (antipodeComponent k F X) r a))

theorem antipode_app (a : End F) (X : C) :
    (antipode k F a).asHom.app X = antipodeComponent k F X a := rfl

/-- The antipode moves the action at the dual across evaluation. -/
theorem antipode_evaluation (a : End F) (X : C) :
    F.obj (Xᘁ) ◁ (antipode k F a).asHom.app X ≫ (mapExactPairing F X (Xᘁ)).evaluation' =
      a.asHom.app (Xᘁ) ▷ F.obj X ≫ (mapExactPairing F X (Xᘁ)).evaluation' :=
  component_evaluation k F X a

/-- The same transposition identity for coevaluation. -/
theorem antipode_coevaluation (a : End F) (X : C) :
    (mapExactPairing F X (Xᘁ)).coevaluation' ≫ (antipode k F a).asHom.app X ▷ F.obj (Xᘁ) =
      (mapExactPairing F X (Xᘁ)).coevaluation' ≫ F.obj X ◁ a.asHom.app (Xᘁ) := by
  let : HasLeftDual (F.obj (Xᘁ)) :=
    { leftDual := F.obj X, exact := mapExactPairing F X (Xᘁ) }
  exact coevaluation_comp_leftAdjointMate (a.asHom.app (Xᘁ))

end CatLib.FiberEnd
