/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Linear structure on the Drinfeld center

Central morphisms form an additive subgroup of the underlying hom group.
If tensoring in the base category is linear, scalar multiplication also
preserves the defining commutative squares.
-/

@[expose] public section
noncomputable section

namespace CategoryTheory.Center

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

instance : (forget C).Faithful where
  map_injective := fun h => Center.ext _ _ h

variable [Preadditive C] [MonoidalPreadditive C]

/-- Morphisms intertwining the half-braidings form an additive subgroup. -/
def centralHoms (X Y : Center C) : AddSubgroup (X.1 ⟶ Y.1) where
  carrier := {f | ∀ U, (f ▷ U) ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ (U ◁ f)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg U
    simp only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, hf U, hg U]
  neg_mem' := by
    intro f hf U
    have hl : U ◁ (-f) = -(U ◁ f) := (tensorLeft U).map_neg
    have hr : (-f) ▷ U = -(f ▷ U) := (tensorRight U).map_neg
    rw [hl, hr, Preadditive.neg_comp, Preadditive.comp_neg, hf U]

/-- Central morphisms identified with the subgroup of their underlying maps. -/
def centralHomEquiv (X Y : Center C) : (X ⟶ Y) ≃ centralHoms X Y where
  toFun f := ⟨f.f, f.comm⟩
  invFun f := ⟨f.1, f.2⟩

instance : Preadditive (Center C) where
  homGroup X Y := (centralHomEquiv X Y).addCommGroup
  add_comp _ _ _ f g h := Center.ext _ _ (Preadditive.add_comp _ _ _ f.f g.f h.f)
  comp_add _ _ _ f g h := Center.ext _ _ (Preadditive.comp_add _ _ _ f.f g.f h.f)

instance : (forget C).Additive where
  map_add := by intros; rfl

instance : MonoidalPreadditive (Center C) := monoidalPreadditive_of_faithful (forget C)

open Limits
open scoped ZeroObject

/-- The zero object has its unique half-braiding, since tensoring preserves zero objects. -/
instance [HasZeroObject C] : HasZeroObject (Center C) := by
  have hr (V : C) : IsZero ((0 : C) ⊗ V) := (tensorRight V).map_isZero (isZero_zero C)
  have hl (V : C) : IsZero (V ⊗ (0 : C)) := (tensorLeft V).map_isZero (isZero_zero C)
  let Z : Center C := ⟨0, {
    β := fun V => (hr V).iso (hl V)
    monoidal := fun V W => (hr (V ⊗ W)).eq_of_src _ _
    naturality := fun {V _} _ => (hr V).eq_of_src _ _ }⟩
  refine ⟨Z, (IsZero.iff_id_eq_zero Z).mpr ?_⟩
  apply (forget C).zero_of_map_zero
  exact (isZero_zero C).eq_of_src _ _

variable (k : Type*) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The linear structure obtained by scalar multiplication of underlying morphisms. -/
@[instance_reducible] def centralHomModule (X Y : Center C) : Module k (X ⟶ Y) := by
  letI : SMul k (X ⟶ Y) := ⟨fun r f => ⟨r • f.f, fun U => by simp⟩⟩
  let F := (forget C).mapAddHom (X := X) (Y := Y)
  exact Function.Injective.module k F (fun _ _ h => Center.ext _ _ h) fun _ _ => rfl

instance : Linear k (Center C) where
  homModule := centralHomModule k
  smul_comp _ _ _ r f g := Center.ext _ _ (Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := Center.ext _ _ (Linear.comp_smul _ _ _ f.f r g.f)

instance : (forget C).Linear k where
  map_smul := by intros; rfl

instance : MonoidalLinear k (Center C) := MonoidalLinear.ofFaithful k (forget C)

section
variable (K : Type*) [Field K] [Linear K C] [MonoidalLinear K C]

/-- A center hom space is finite dimensional whenever the underlying hom space is. -/
instance (X Y : Center C) [FiniteDimensional K (X.1 ⟶ Y.1)] :
    FiniteDimensional K (X ⟶ Y) := by
  let : FiniteDimensional K ((forget C).obj X ⟶ (forget C).obj Y) :=
    inferInstanceAs (FiniteDimensional K (X.1 ⟶ Y.1))
  exact FiniteDimensional.of_injective ((forget C).mapLinearMap K) (forget C).map_injective

end
end CategoryTheory.Center
