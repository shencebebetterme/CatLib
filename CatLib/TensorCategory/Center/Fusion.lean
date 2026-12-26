/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Center.lean
  Copyright (c) 2021 Kim Morrison. Authors: Kim Morrison
-/
public import CatLib.FusionCategory.Center.Sections
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Linear structures inherited by the Drinfeld center

The underlying addition and scalar multiplication are uniquely determined by
the requirement that the forgetful functor be additive and linear.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Center
open MonoidalCategory
universe w v u

section Monoidal
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

@[simp] theorem forget_map_homMk {X Y : Center C} (f : X.1 ⟶ Y.1)
    (comm : ∀ U : C, f ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ f) :
    (forget C).map (Hom.mk f comm : X ⟶ Y) = f := rfl

/-- The half-braiding of a tensor product in the Drinfeld centre: first the second factor is
moved across, then the first. -/
theorem halfBraiding_tensorObj (X Y : Center C) (U : C) :
    ((X ⊗ Y).2.β U).hom =
      (α_ _ _ _).hom ≫ (forget C).obj X ◁ (Y.2.β U).hom ≫ (α_ _ _ _).inv ≫
        (X.2.β U).hom ▷ (forget C).obj Y ≫ (α_ _ _ _).hom :=
  rfl

/-- The braiding of the Drinfeld centre is the half-braiding of its first argument at the
underlying object of the second. -/
@[simp]
theorem forget_map_braiding_hom (X Y : Center C) :
    (forget C).map (β_ X Y).hom = (X.2.β ((forget C).obj Y)).hom :=
  rfl

end Monoidal

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

section

variable {X Y : Center C}

@[simp]
theorem zero_f : (0 : X ⟶ Y).f = 0 :=
  rfl

@[simp]
theorem add_f (f g : X ⟶ Y) : (f + g).f = f.f + g.f :=
  rfl

@[simp]
theorem neg_f (f : X ⟶ Y) : (-f).f = -f.f :=
  rfl

@[simp]
theorem sub_f (f g : X ⟶ Y) : (f - g).f = f.f - g.f :=
  rfl

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

@[simp]
theorem smul_f (r : k) (f : X ⟶ Y) : (r • f).f = r • f.f := rfl

end

/-- A sum of morphisms of the Drinfeld centre has the sum of the underlying morphisms as its
underlying morphism. -/
theorem forget_map_add {X Y : Center C} (f g : X ⟶ Y) :
    (forget C).map (f + g) = (forget C).map f + (forget C).map g :=
  rfl

/-- The zero morphism of the Drinfeld centre has underlying morphism zero. -/
theorem forget_map_zero (X Y : Center C) :
    (forget C).map (0 : X ⟶ Y) = 0 :=
  rfl

/-- A scalar multiple of a morphism of the Drinfeld centre has the scalar multiple of the
underlying morphism as its underlying morphism. -/
theorem forget_map_smul (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]
    {X Y : Center C} (r : k) (f : X ⟶ Y) :
    (forget C).map (r • f) = r • (forget C).map f :=
  rfl

/-- The additive structure of the Drinfeld centre is the only one for which the forgetful
functor is additive. -/
theorem existsUnique_preadditive :
    ∃! P : Preadditive (Center C),
      @Functor.Additive (Center C) C _ _ P _ (forget C) := by
  refine ⟨instPreadditive_catLib, inferInstance, ?_⟩
  intro P hP
  have key : ∀ X Y : Center C, P.homGroup X Y = instPreadditive_catLib.homGroup X Y := by
    intro X Y
    refine AddCommGroup.ext ?_
    funext f g
    exact (forget C).map_injective (@Functor.map_add _ _ _ _ P _ (forget C) hP X Y f g)
  cases P with
  | mk hg ac ca =>
    have : hg = instPreadditive_catLib.homGroup := funext fun X => funext fun Y => key X Y
    subst this
    rfl

/-- The `k`-linear structure of the Drinfeld centre is the only one for which the forgetful
functor is `k`-linear. -/
theorem existsUnique_linear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    ∃! L : Linear k (Center C),
      @Functor.Linear k _ (Center C) C _ _ _ _ L _ (forget C) := by
  refine ⟨instLinear_catLib k, inferInstance, ?_⟩
  intro L hL
  have key : ∀ X Y : Center C, L.homModule X Y = (instLinear_catLib k).homModule X Y := by
    intro X Y
    refine Module.ext' _ _ ?_
    intro r f
    exact (forget C).map_injective (@Functor.Linear.map_smul k _ _ _ _ _ _ _ L _ (forget C) hL X Y f r)
  cases L with
  | mk hm sc cs =>
    have : hm = (instLinear_catLib k).homModule := funext fun X => funext fun Y => key X Y
    subst this
    rfl

end Linear

section Inherited

/-- The forgetful functor preserves addition and scalar multiplication for
the given pair of structures on the center. -/
def IsInherited (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [Preadditive (Center C)]
    [Linear k (Center C)] : Prop :=
  (∀ {X Y : Center C} (f g : X ⟶ Y),
    (forget C).map (f + g) = (forget C).map f + (forget C).map g) ∧
  ∀ {X Y : Center C} (r : k) (f : X ⟶ Y),
    (forget C).map (r • f) = r • (forget C).map f

variable (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The additive structure and the `k`-linear structure of the Drinfeld centre are inherited
from `C`. -/
theorem isInherited : IsInherited k C :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable {k C}

omit [MonoidalLinear k C] in
/-- An inherited additive structure of the Drinfeld centre is its additive structure. -/
theorem IsInherited.preadditive_eq {P : Preadditive (Center C)}
    {L : @Linear k _ (Center C) _ P} (h : @IsInherited k _ C _ _ _ _ P L) :
    P = instPreadditive_catLib :=
  existsUnique_preadditive.unique (y₁ := P) (y₂ := instPreadditive_catLib)
    ⟨fun {_ _ f g} => h.1 f g⟩ inferInstance

/-- An inherited linear structure over the additive structure of the Drinfeld centre is its
linear structure. -/
theorem IsInherited.linear_eq {L : Linear k (Center C)}
    (h : @IsInherited k _ C _ _ _ _ instPreadditive_catLib L) : L = instLinear_catLib k :=
  (existsUnique_linear k).unique (y₁ := L) (y₂ := instLinear_catLib k)
    ⟨fun f r => h.2 r f⟩ inferInstance

end Inherited

end CategoryTheory.Center
