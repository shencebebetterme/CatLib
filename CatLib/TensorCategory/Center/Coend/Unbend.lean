/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A conjugation coend gives a universal dinatural family.
-/
public import CatLib.TensorCategory.Center.Coend.CoendBridge
public import CatLib.CategoryTheory.Cowedge

@[expose] public section
/-!
# From conjugation coends to coends of `Y ↦ Yᘁ ⊗ V ⊗ Y`

The converse of `CentralMonad.conjCoendOfUniversal`: in a monoidal category with right duals the
family `CentralMonad.unbend K` of a conjugation coend `K` of `V`, obtained with an evaluation, is
dinatural and universal among dinatural families.
-/

open CategoryTheory MonoidalCategory Limits CatLib.HopfDouble

universe v u

namespace CategoryTheory.CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V : C}
  (K : ConjCoend V)

/-- The family `Yᘁ ⊗ V ⊗ Y ⟶ T` obtained from the universal family of a conjugation coend by an
evaluation of `Y`. -/
noncomputable def unbend (Y : C) : (Yᘁ : C) ⊗ V ⊗ Y ⟶ K.T :=
  K.toUniversal.part.coeff Y

/-- Bending the family gives the universal family back. -/
@[simp]
theorem bend_unbend (Y : C) : bend (unbend K) Y = K.u Y :=
  (tensorLeftHomEquiv (V ⊗ Y) Y (Yᘁ : C) K.T).apply_symm_apply _

/-- The family of a conjugation coend is dinatural. -/
theorem isDinatural_unbend : IsDinatural (unbend K) :=
  fun _ _ f => K.toUniversal.part.dinatural f

/-- The family of a conjugation coend is universal among dinatural families. -/
theorem existsUnique_unbend_comp {W : C} (g : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W)
    (hg : IsDinatural g) : ∃! h : K.T ⟶ W, ∀ Y, unbend K Y ≫ h = g Y :=
  Cowedge.existsUnique_desc K.toUniversal.isColimit (Cowedge.mk W g (fun _ _ f => hg f))

end CategoryTheory.CentralMonad
