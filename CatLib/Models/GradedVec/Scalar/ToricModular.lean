/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.FusionPivotal
public import CatLib.Models.GradedVec.Scalar.Pivotal.Laws
public import CatLib.Models.GradedVec.Scalar.ToricCenter

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Modular data of the twisted quantum double of a finite group and of the toric code -/

open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

universe u v

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

open groupCohomology

section Dimension

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- Every representative of a class of simple objects of `Vec_G^ω` has dimension `1`. -/
theorem scalarDim_simpleClass_out (a : SimpleClass (VecG k ω)) :
    ChosenPivotal.scalarRightDim k a.rep = 1 := by
  obtain ⟨g, rfl⟩ := (simpleClassEquiv k ω).surjective a
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k ω g
  rw [ChosenPivotal.scalarRightDim_eq_of_iso k e, scalarDim_eq, Fintype.card_unique, Nat.cast_one]

/-- The dimension of the spherical fusion category `Vec_G^ω` of a finite group is the order of
the group. -/
theorem pivotalCategoryDim_eq_card [Finite G] :
    ChosenPivotal.categoryDim k (fun a : SimpleClass (VecG k ω) => a.rep) =
      (Nat.card G : k) := by
  have h : ∀ a : SimpleClass (VecG k ω), ChosenPivotal.scalarRightDim k a.rep ^ 2 = 1 := fun a => by
    rw [scalarDim_simpleClass_out, one_pow]
  have : Fintype (SimpleClass (VecG k ω)) := Fintype.ofFinite _
  rw [ChosenPivotal.categoryDim, finsum_congr h, finsum_eq_sum_of_fintype, Finset.sum_const,
    Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card,
    Nat.card_congr (simpleClassEquiv k ω)]

/-- The dimension of `Vec_G^ω` is not zero when the order of the group is invertible. -/
theorem categoryDim_ne_zero [Finite G] (hG : (Nat.card G : k) ≠ 0) :
    ChosenPivotal.categoryDim k (fun a : SimpleClass (VecG k ω) => a.rep) ≠ 0 := by
  rw [pivotalCategoryDim_eq_card]
  exact hG

end Dimension

section Double

variable (k : Type u) [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]
  (ω : mulCocycles₃ G kˣ)

/-- **The twisted quantum double of a finite group is modular.** Over an algebraically closed
field in which the order of the finite group `G` is invertible, the Drinfeld centre of
`Vec_G^ω`, with its braiding and the twist of the pivotal structure that it inherits from the
canonical pivotal structure of `Vec_G^ω`, is a modular category. -/
theorem isModular_pivotalTwist_drinfeldCenter (hG : (Nat.card G : k) ≠ 0) :
    IsModular k (pivotalTwist (DrinfeldCenter (VecG k ω)) pivotalIso pivotalIso_naturality) :=
  DrinfeldCenter.isModular_pivotalTwist k inferInstance (categoryDim_ne_zero k ω hG)

/-- The dimension of the Drinfeld centre of `Vec_G^ω` is the square of the order of `G`. -/
theorem categoryDim_drinfeldCenter (hG : (Nat.card G : k) ≠ 0) :
    ChosenPivotal.categoryDim k
        (fun a : SimpleClass (DrinfeldCenter (VecG k ω)) => a.rep) = (Nat.card G : k) ^ 2 := by
  rw [DrinfeldCenter.categoryDim_eq_sq k inferInstance (categoryDim_ne_zero k ω hG),
    pivotalCategoryDim_eq_card]

end Double

section CentralCharge

variable {G : Type v} [Group G] [Finite G] (ω : mulCocycles₃ G ℂˣ)

end CentralCharge

section Trace

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The right trace of an endomorphism of an object of the Drinfeld centre of `Vec_G^ω`, for
the pivotal structure that the centre inherits, is the trace of the matrix of the underlying
endomorphism of graded vector spaces. -/
theorem rightTrace_drinfeldCenter {X : DrinfeldCenter (VecG k ω)} (f : X ⟶ X) :
    ChosenPivotal.leftTrace f =
      (mat ((DrinfeldCenter.forget (VecG k ω)).map f)).trace •
        𝟙 (𝟙_ (DrinfeldCenter (VecG k ω))) := by
  apply (DrinfeldCenter.forget (VecG k ω)).map_injective
  rw [DrinfeldCenter.forget_map_rightTrace, rightTrace_eq, DrinfeldCenter.forget_map_smul,
    CategoryTheory.Functor.map_id]
  rfl

/-- The trace of an endomorphism of an object of the Drinfeld centre of `Vec_G^ω` with respect
to the twist of the pivotal structure of the centre is the trace of the matrix of the
underlying endomorphism of graded vector spaces. -/
theorem ribbonTrace_pivotalTwist_drinfeldCenter {X : DrinfeldCenter (VecG k ω)} (f : X ⟶ X) :
    ribbonTrace (pivotalTwist (DrinfeldCenter (VecG k ω)) pivotalIso pivotalIso_naturality) f =
      (mat ((DrinfeldCenter.forget (VecG k ω)).map f)).trace •
        𝟙 (𝟙_ (DrinfeldCenter (VecG k ω))) := by
  rw [ribbonTrace, pivotalTwist_hom_app_comp_drinfeldMorphism]
  exact rightTrace_drinfeldCenter f

end Trace

section Toric

variable {k : Type u} [Field k]

end Toric

end VecG

end CatLib.TensorCategory
