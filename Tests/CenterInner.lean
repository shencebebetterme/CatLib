/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:10:44 +08:00
-/
import CatLib.FusionCategory.Center.CanonicalOrbit
import CatLib.FusionCategory.Center.BraidedInduction

/-! # Exactness and descent for the inner action -/

noncomputable section
open CategoryTheory CatLib CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] {m : C} (h : IsTensorInvertible m)

example : MonoidallyIsomorphic (𝟭 C) h.conjugation ↔ Nonempty (HalfBraiding m) :=
  h.trivial_conjugation_iff

example : MonoidallyIsomorphic (Center.forget C) (Center.forget C ⋙ h.conjugation) :=
  h.conjugation_forget

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

example : Function.MulExact (forgetUnits C) (innerHom k C) := forgetUnits_exact k C

example [BraidedCategory C] : Function.Injective (inductionHom k C) :=
  inductionHom_injective k

example [BraidedCategory C] : Function.Injective (braidedInductionHom k C) :=
  braidedInductionHom_injective k C

end

section
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FiniteTensorCategory k C]

example : Function.MulExact (innerHom k C) (inductionHom k C) := innerHom_exact k C

example : Function.Injective (inductionHom k C) ↔
    ∀ X : C, IsTensorInvertible X → Nonempty (HalfBraiding X) :=
  inductionHom_injective_iff_halfBraiding k C

example : TensorAutEquivClass k C ⧸ (innerHom k C).range ≃* (inductionHom k C).range :=
  outerEquivInduction k C

example (F G : LinearTensorAutoequivalence k C) :
    inductionHom k C (TensorAutEquivClass.of F) = inductionHom k C (TensorAutEquivClass.of G) ↔
      ∃ (X : C) (h : IsTensorInvertible X),
        MonoidallyIsomorphic (F.functor ⋙ h.conjugation) G.functor :=
  inductionHom_eq_iff k C F G

end

section
variable {k : Type*} [Field k] [IsAlgClosed k] {B C : Type*}
    [Category* B] [FiniteTensorCategory k B] [Category* C] [FiniteTensorCategory k C]
    (E : LinearBraidedEquivalence k (Center B) (Center C))
open CatLib.CentralEnd

example : TensorAutEquivClass k C ⧸ (innerHom k C).range ≃*
    MulAction.stabilizer (BraidedAutEquivClass k (Center C)) (canonicalAlgebraClass k C) :=
  outerEquivStabilizer k C

example : TensorCategory.IsTensorEquivalent k B C ↔
    canonicalAlgebraClass k C ∈ MulAction.orbit (BraidedAutEquivClass k (Center C))
      (E.algebraClasses (canonicalAlgebraClass k B)) :=
  tensor_iff_canonical_orbit E

end

section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {A B C : Type*} [Category* A] [FusionCategory k A] [BraidedCategory A]
    [Category* B] [FusionCategory k B] [Category* C] [FusionCategory k C]
    (E : LinearBraidedEquivalence k (Center B) A)
    (F : LinearBraidedEquivalence k (Center C) A)
attribute [local instance] FusionCategory.center

example : TensorCategory.IsTensorEquivalent k B C ↔
    F.condensableClasses (canonicalCondensable k C) ∈ MulAction.orbit (BraidedAutEquivClass k A)
      (E.condensableClasses (canonicalCondensable k B)) :=
  tensor_iff_common_condensable_orbit E F

end
