/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R715.
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Algebra.Module.ULift
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Adjoining an orthogonal object with scalar endomorphisms -/

@[expose] public section
open CategoryTheory Module

namespace CatLib

universe u v

variable (k : Type) [Field k] (B : Type u) [Category.{v} B] [Preadditive B] [Linear k B]

/-- The objects of `B` and one more, `none`. -/
structure AdjoinPoint (k : Type) (B : Type u) : Type u where
  /-- An old object, or `none` for the new one. -/
  val : Option B

namespace AdjoinPoint

variable {k B}

/-- The morphism spaces of the enlarged category. -/
abbrev Hom : AdjoinPoint k B → AdjoinPoint k B → Type v
  | ⟨some a⟩, ⟨some b⟩ => a ⟶ b
  | ⟨none⟩, ⟨none⟩ => ULift.{v} k
  | ⟨some _⟩, ⟨none⟩ => PUnit
  | ⟨none⟩, ⟨some _⟩ => PUnit

/-- The morphism spaces are abelian groups. -/
noncomputable instance addCommGroupHom : ∀ x y : AdjoinPoint k B, AddCommGroup (Hom x y)
  | ⟨some a⟩, ⟨some b⟩ => inferInstanceAs (AddCommGroup (a ⟶ b))
  | ⟨none⟩, ⟨none⟩ => inferInstanceAs (AddCommGroup (ULift.{v} k))
  | ⟨some _⟩, ⟨none⟩ => inferInstanceAs (AddCommGroup PUnit.{v + 1})
  | ⟨none⟩, ⟨some _⟩ => inferInstanceAs (AddCommGroup PUnit.{v + 1})

/-- The morphism spaces are vector spaces. -/
noncomputable instance moduleHom : ∀ x y : AdjoinPoint k B, Module k (Hom x y)
  | ⟨some a⟩, ⟨some b⟩ => inferInstanceAs (Module k (a ⟶ b))
  | ⟨none⟩, ⟨none⟩ => inferInstanceAs (Module k (ULift.{v} k))
  | ⟨some _⟩, ⟨none⟩ => inferInstanceAs (Module k PUnit.{v + 1})
  | ⟨none⟩, ⟨some _⟩ => inferInstanceAs (Module k PUnit.{v + 1})

/-- Composition: that of `B`, multiplication of scalars, and zero otherwise. -/
noncomputable def comp : ∀ {x y z : AdjoinPoint k B}, Hom x y → Hom y z → Hom x z
  | ⟨some _⟩, ⟨some _⟩, ⟨some _⟩, f, g => f ≫ g
  | ⟨none⟩, ⟨none⟩, ⟨none⟩, f, g => ⟨f.down * g.down⟩
  | _, _, _, _, _ => 0

/-- The identities. -/
def id : ∀ x : AdjoinPoint k B, Hom x x
  | ⟨some a⟩ => 𝟙 a
  | ⟨none⟩ => ⟨1⟩

/-- The enlarged category. -/
noncomputable instance category : Category.{v} (AdjoinPoint k B) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ f
    · exact ULift.ext (one_mul f.down)
    · rfl
    · rfl
    · exact Category.id_comp f
  comp_id := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ f
    · exact ULift.ext (mul_one f.down)
    · rfl
    · rfl
    · exact Category.comp_id f
  assoc := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩ ⟨_ | d⟩ f g h <;>
      simp [comp, Category.assoc, mul_assoc] <;> rfl

omit [Linear k B] in
/-- A zero morphism is the sum of two zero morphisms. -/
private theorem zero_eq_add {x y : AdjoinPoint k B} : (0 : Hom x y) = 0 + 0 :=
  (add_zero 0).symm

/-- A zero morphism is any multiple of itself. -/
private theorem zero_eq_smul (r : k) {x y : AdjoinPoint k B} : (0 : Hom x y) = r • 0 :=
  (smul_zero r).symm

/-- The enlarged category is preadditive. -/
noncomputable instance preadditive : Preadditive (AdjoinPoint k B) where
  homGroup := addCommGroupHom
  add_comp := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩ f f' g
    · exact ULift.ext (add_mul f.down f'.down g.down)
    iterate 6 exact zero_eq_add
    exact Preadditive.add_comp (C := B) _ _ _ f f' g
  comp_add := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩ f g g'
    · exact ULift.ext (mul_add f.down g.down g'.down)
    iterate 6 exact zero_eq_add
    exact Preadditive.comp_add (C := B) _ _ _ f g g'

/-- The enlarged category is linear. -/
noncomputable instance linear : Linear k (AdjoinPoint k B) where
  homModule := moduleHom
  smul_comp := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩ r f g
    · exact ULift.ext (smul_mul_assoc r f.down g.down)
    iterate 6 exact zero_eq_smul r
    exact Linear.smul_comp (C := B) _ _ _ r f g
  comp_smul := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩ f r g
    · exact ULift.ext (mul_smul_comm r f.down g.down)
    iterate 6 exact zero_eq_smul r
    exact Linear.comp_smul (C := B) _ _ _ f r g

variable (k B) in
/-- The inclusion of the old objects. -/
def inclusion : B ⥤ AdjoinPoint k B where
  obj b := ⟨some b⟩
  map f := f

instance : (inclusion k B).Full where map_surjective f := ⟨f, rfl⟩

instance : (inclusion k B).Faithful where map_injective h := h

instance : (inclusion k B).Additive where

instance : (inclusion k B).Linear k where

omit [Linear k B] in
/-- The new object is isomorphic to no old one. -/
theorem isEmpty_iso (b : B) : IsEmpty ((⟨none⟩ : AdjoinPoint k B) ≅ ⟨some b⟩) :=
  ⟨fun e => one_ne_zero (α := k) (congrArg ULift.down e.hom_inv_id).symm⟩

end AdjoinPoint
end CatLib
