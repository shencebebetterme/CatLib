/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:55:40 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveClasses

/-! # The Grothendieck bimodule of projectives (EGNO, Proposition 6.1.1)

The left and right tensor actions of actual objects descend through the
short exact sequence relations in the Grothendieck ring. The associator
makes the resulting endomorphisms commute. The module structures are
explicit so the choice of covers never enters global instance search.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]

/-- To prove a property on the Grothendieck ring, it suffices to check it on
`-1` and actual objects and to prove closure under addition and multiplication. -/
@[elab_as_elim]
theorem GrothendieckRing.induction_on {motive : GrothendieckRing C → Prop}
    (x : GrothendieckRing C) (neg_one : motive (-1)) (of : ∀ X : C, motive (.of X))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) : motive x := by
  obtain ⟨z, rfl⟩ := RingQuot.mkRingHom_surjective _ x
  induction z using FreeRing.induction_on with
  | neg_one => simpa using neg_one
  | of X => exact of X
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
  | mul _ _ hx hy => rw [map_mul]; exact mul _ _ hx hy

namespace SimpleProjectiveCovers
variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]
  [Fintype (SimpleClass C)] [RigidCategory C] [MonoidalPreadditive C]
  (P : SimpleProjectiveCovers C) (hs : IsSplit k C)

local notation "K" => ProjectiveGrothendieckGroup C
local notation "E" => Module.End ℤ K

/-- The endomorphism of `K₀(C)` induced by the functor `X ⊗ -`. -/
def leftTensor (X : C) : E :=
  P.mapProjectives k (tensorLeft X) (fun Q _ => projective_tensor_left X Q)

/-- The endomorphism of `K₀(C)` induced by the functor `- ⊗ X`. -/
def rightTensor (X : C) : E :=
  P.mapProjectives k (tensorRight X) (fun Q _ => projective_tensor_right Q X)

include hs in
theorem leftTensor_class (X Q : C) [Projective Q] :
    letI := projective_tensor_left X Q
    P.leftTensor k X (P.projectiveClass k Q) = P.projectiveClass k (X ⊗ Q) :=
  P.mapProjectives_apply k hs (tensorLeft X) (fun Q _ => projective_tensor_left X Q) Q

include hs in
theorem rightTensor_class (X Q : C) [Projective Q] :
    letI := projective_tensor_right Q X
    P.rightTensor k X (P.projectiveClass k Q) = P.projectiveClass k (Q ⊗ X) :=
  P.mapProjectives_apply k hs (tensorRight X) (fun Q _ => projective_tensor_right Q X) Q

section
attribute [local instance] projective_tensor_left
/-- The left action of the Grothendieck ring on virtual projectives.
The short exact relation descends because tensoring with a projective
turns each short exact sequence into a split exact sequence. -/
def leftRepresentation (hs : IsSplit k C) : GrothendieckRing C →+* E :=
  GrothendieckRing.lift (P.leftTensor k)
    (fun e => by
      apply P.projectiveClass_ext k hs
      intro i
      rw [P.leftTensor_class k hs, P.leftTensor_class k hs]
      exact P.projectiveClass_iso k (e ⊗ᵢ Iso.refl _))
    (fun S h => by
      apply P.projectiveClass_ext k hs
      intro i
      rw [LinearMap.add_apply, P.leftTensor_class k hs, P.leftTensor_class k hs,
        P.leftTensor_class k hs]
      let T := S.map (tensorRight (P.obj i))
      have : Projective T.X₁ := projective_tensor_left S.X₁ (P.obj i)
      have : Projective T.X₂ := projective_tensor_left S.X₂ (P.obj i)
      have : Projective T.X₃ := projective_tensor_left S.X₃ (P.obj i)
      exact P.projectiveClass_shortExact k T (tensorRight_shortExact _ h))
    (fun X Y => by
      apply P.projectiveClass_ext k hs
      intro i
      rw [Module.End.mul_apply, P.leftTensor_class k hs, P.leftTensor_class k hs,
        P.leftTensor_class k hs]
      exact P.projectiveClass_iso k (α_ X Y _))
    (by
      apply P.projectiveClass_ext k hs
      intro i
      rw [Module.End.one_apply, P.leftTensor_class k hs]
      exact P.projectiveClass_iso k (λ_ (P.obj i)))
end

section
attribute [local instance] projective_tensor_right

/-- Right multiplication reverses the composition order of endomorphisms,
giving a ring map into the opposite endomorphism ring. -/
def rightRepresentation (hs : IsSplit k C) : GrothendieckRing C →+* Eᵐᵒᵖ :=
  GrothendieckRing.lift (fun X => MulOpposite.op (P.rightTensor k X))
    (fun e => by
      apply congrArg MulOpposite.op
      apply P.projectiveClass_ext k hs
      intro i
      rw [P.rightTensor_class k hs, P.rightTensor_class k hs]
      exact P.projectiveClass_iso k (Iso.refl _ ⊗ᵢ e))
    (fun S h => by
      apply congrArg MulOpposite.op
      apply P.projectiveClass_ext k hs
      intro i
      simp only [LinearMap.add_apply, MulOpposite.unop_op, P.rightTensor_class k hs]
      let T := S.map (tensorLeft (P.obj i))
      have : Projective T.X₁ := projective_tensor_right (P.obj i) S.X₁
      have : Projective T.X₂ := projective_tensor_right (P.obj i) S.X₂
      have : Projective T.X₃ := projective_tensor_right (P.obj i) S.X₃
      exact P.projectiveClass_shortExact k T (tensorLeft_shortExact _ h))
    (fun X Y => by
      apply congrArg MulOpposite.op
      apply P.projectiveClass_ext k hs
      intro i
      simp only [Module.End.mul_apply, MulOpposite.unop_op, P.rightTensor_class k hs]
      exact P.projectiveClass_iso k (α_ _ X Y).symm)
    (by
      apply congrArg MulOpposite.op
      apply P.projectiveClass_ext k hs
      intro i
      rw [Module.End.one_apply, P.rightTensor_class k hs]
      exact P.projectiveClass_iso k (ρ_ (P.obj i)))
end

@[simp] theorem leftRepresentation_of (X : C) :
    P.leftRepresentation k hs (GrothendieckRing.of X) = P.leftTensor k X :=
  GrothendieckRing.lift_of ..

@[simp] theorem rightRepresentation_of (X : C) :
    P.rightRepresentation k hs (GrothendieckRing.of X) = MulOpposite.op (P.rightTensor k X) :=
  GrothendieckRing.lift_of ..

/-- The two actions commute on all virtual classes. On object generators
this is the isomorphism `X ⊗ (Q ⊗ Y) ≅ (X ⊗ Q) ⊗ Y`. -/
theorem representations_commute (x y : GrothendieckRing C) :
    Commute (P.leftRepresentation k hs x) (P.rightRepresentation k hs y).unop := by
  induction x using GrothendieckRing.induction_on with
  | neg_one => simp
  | add _ _ ha hb => rw [map_add]; exact ha.add_left hb
  | mul _ _ ha hb => rw [map_mul]; exact ha.mul_left hb
  | of X =>
    induction y using GrothendieckRing.induction_on with
    | neg_one => simp
    | add _ _ ha hb => rw [map_add, MulOpposite.unop_add]; exact ha.add_right hb
    | mul _ _ ha hb => rw [map_mul, MulOpposite.unop_mul]; exact hb.mul_right ha
    | of Y =>
      rw [leftRepresentation_of, rightRepresentation_of, MulOpposite.unop_op]
      apply P.projectiveClass_ext k hs
      intro i
      have := projective_tensor_right (P.obj i) Y
      have := projective_tensor_left X (P.obj i)
      have := projective_tensor_left X (P.obj i ⊗ Y)
      have := projective_tensor_right (X ⊗ P.obj i) Y
      rw [Module.End.mul_apply, Module.End.mul_apply, P.rightTensor_class k hs,
        P.leftTensor_class k hs, P.leftTensor_class k hs, P.rightTensor_class k hs]
      exact P.projectiveClass_iso k (α_ X (P.obj i) Y).symm

/-- The left module structure of EGNO 6.1.1. -/
abbrev leftModule (hs : IsSplit k C) : Module (GrothendieckRing C) K :=
  Module.compHom K (P.leftRepresentation k hs)

/-- The right module structure of EGNO 6.1.1. -/
abbrev rightModule (hs : IsSplit k C) : Module (GrothendieckRing C)ᵐᵒᵖ K :=
  Module.compHom K ((RingEquiv.opOp E).symm.toRingHom.comp (RingHom.op (P.rightRepresentation k hs)))

/-- EGNO 6.1.1. The tensor actions make `K₀(C)` a `Gr(C)`-bimodule. -/
theorem projectiveBimodule :
    letI := P.leftModule k hs
    letI := P.rightModule k hs
    SMulCommClass (GrothendieckRing C) (GrothendieckRing C)ᵐᵒᵖ K := by
  let := P.leftModule k hs
  let := P.rightModule k hs
  constructor
  intro x y z
  exact DFunLike.congr_fun (P.representations_commute k hs x y.unop).eq z

end SimpleProjectiveCovers
end CatLib
