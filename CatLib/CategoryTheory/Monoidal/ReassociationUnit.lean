/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:06:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PentagonInduction
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! # Saavedra units for a tensor bifunctor with reassociation

A cancellable object `U` with an isomorphism `u : U ⊗ U ≅ U` determines
both unit constraints. The triangle follows from the pentagon on `X,U,U,Y`
and cancellation of isomorphisms. No associativity of `u` is assumed.

See Joachim Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349).
Here all associators are kept explicit.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] (A : TensorReassociation C)

section Source
open MonoidalCategory

variable {B : Type*} [Category* B] [MonoidalCategory B] (J : B ⥤ C)
  (μ : ∀ X Y, A.tensor (J.obj X) (J.obj Y) ≅ J.obj (X ⊗ Y))
  (natural : ∀ {X Y X' Y' : B} (f : X ⟶ Y) (g : X' ⟶ Y'),
    A.map (J.map f) (J.map g) ≫ (μ Y Y').hom = (μ X X').hom ≫ J.map (f ⊗ₘ g))
  (associativity : ∀ X Y Z, A.right (μ X Y).hom (J.obj Z) ≫ (μ (X ⊗ Y) Z).hom ≫
    J.map (α_ X Y Z).hom = A.α (J.obj X) (J.obj Y) (J.obj Z) ≫
      A.left (J.obj X) (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom)

include natural associativity

/-- A tensor comparison with a monoidal source transports the triangle
to the image of `J`. This uses no coherence away from that image. -/
theorem triangle_of_functor (X Y : B) :
    A.α (J.obj X) (J.obj (𝟙_ B)) (J.obj Y) ≫
      A.left (J.obj X) ((μ (𝟙_ B) Y).hom ≫ J.map (λ_ Y).hom) =
    A.right ((μ X (𝟙_ B)).hom ≫ J.map (ρ_ X).hom) (J.obj Y) := by
  have left : A.left (J.obj X) (J.map (λ_ Y).hom) ≫ (μ X Y).hom =
      (μ X (𝟙_ B ⊗ Y)).hom ≫ J.map (X ◁ (λ_ Y).hom) := by
    simpa only [Functor.map_id, id_tensorHom] using natural (𝟙 X) (λ_ Y).hom
  have right : A.right (J.map (ρ_ X).hom) (J.obj Y) ≫ (μ X Y).hom =
      (μ (X ⊗ 𝟙_ B) Y).hom ≫ J.map ((ρ_ X).hom ▷ Y) := by
    simpa only [Functor.map_id, tensorHom_id] using natural (ρ_ X).hom (𝟙 Y)
  apply (cancel_mono (μ X Y).hom).mp
  simp only [A.left_comp, A.right_comp, Category.assoc, left, right]
  simpa only [Category.assoc, ← J.map_comp, triangle] using
    congrArg (· ≫ J.map (X ◁ (λ_ Y).hom)) (associativity X (𝟙_ B) Y).symm

/-- For `U = J(𝟙)` the multiplication `u = μ ≫ J(λ)` is associative even
when the target reassociation does not satisfy the pentagon. -/
theorem unit_associative_of_functor :
    let U := J.obj (𝟙_ B)
    let u := μ (𝟙_ B) (𝟙_ B) ≪≫ J.mapIso (λ_ (𝟙_ B))
    A.α U U U ≫ A.left U u.hom = A.right u.hom U := by
  simpa only [Iso.trans_hom, Functor.mapIso_hom, unitors_equal] using
    A.triangle_of_functor J μ natural associativity (𝟙_ B) (𝟙_ B)

end Source

local infixr:70 " ⊗ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

/-- Left tensoring `Y ↦ X ⊗ Y` before choosing a unit. -/
def tensorLeft (X : C) : C ⥤ C where
  obj Y := X ⊗ Y
  map f := X ◁ f
  map_id Y := A.map_id X Y
  map_comp f g := A.left_comp X f g

/-- Right tensoring `Y ↦ Y ⊗ X` before choosing a unit. -/
def tensorRight (X : C) : C ⥤ C where
  obj Y := Y ⊗ X
  map f := f ▷ X
  map_id Y := A.map_id Y X
  map_comp f g := A.right_comp f g X

/-- A single pentagon on `X,U,U,Y` suffices for the triangle at `X,Y`.
Here `L` and `R` need only satisfy the two contraction equations at these objects. -/
theorem triangle_of_contractions {U X Y : C} (u : U ⊗ U ⟶ U)
    (L : U ⊗ Y ⟶ Y) (R : X ⊗ U ≅ X) (pent : A.PentagonAt Y)
    [Mono (A.α X U Y)]
    (hl : A.α U U Y ≫ U ◁ L = u ▷ Y)
    (hr : A.α X U U ≫ X ◁ u = R.hom ▷ U) :
    A.α X U Y ≫ X ◁ L = R.hom ▷ Y := by
  have h : A.α (X ⊗ U) U Y ≫ (X ⊗ U) ◁ L = (R.hom ▷ U) ▷ Y := by
    apply (cancel_mono (A.α X U Y)).mp
    rw [Category.assoc, A.naturality_last, ← pent.eq_assoc, ← A.left_comp, hl,
      ← A.naturality_middle, ← Category.assoc, ← A.right_comp, hr]
  have : IsIso (R.hom ▷ U) := (A.tensorRight U).map_isIso R.hom
  have : IsIso ((R.hom ▷ U) ▷ Y) := (A.tensorRight Y).map_isIso (R.hom ▷ U)
  apply (cancel_epi ((R.hom ▷ U) ▷ Y)).mp
  rw [A.naturality_first_assoc, ← A.exchange, ← Category.assoc, h]

variable (iso : ∀ X Y Z, IsIso (A.α X Y Z)) (pent : ∀ Z, A.PentagonAt Z)
  {U : C} (u : A.tensor U U ≅ U) (l : (A.tensorLeft U).FullyFaithful)
  (r : (A.tensorRight U).FullyFaithful)

/-- Recover `λ X : U ⊗ X ≅ X` by cancelling `U` on the left of
`α U U X ≫ U ◁ (λ X).hom = u.hom ▷ X`. -/
def unitLeft (X : C) : U ⊗ X ≅ X := by
  let := iso U U X
  exact l.preimageIso ((asIso (A.α U U X)).symm ≪≫ (A.tensorRight X).mapIso u)

/-- Recover `ρ X : X ⊗ U ≅ X` by cancelling `U` on the right of
`(ρ X).hom ▷ U = α X U U ≫ X ◁ u.hom`. -/
def unitRight (X : C) : X ⊗ U ≅ X := by
  let := iso X U U
  exact r.preimageIso (asIso (A.α X U U) ≪≫ (A.tensorLeft X).mapIso u)

@[reassoc] theorem unitLeft_eq (X : C) :
    A.α U U X ≫ U ◁ (A.unitLeft iso u l X).hom = u.hom ▷ X := by
  let := iso U U X
  change A.α U U X ≫ (A.tensorLeft U).map (l.preimage _) = _
  rw [l.map_preimage]
  exact IsIso.hom_inv_id_assoc _ _

@[reassoc] theorem unitRight_eq (X : C) :
    (A.unitRight iso u r X).hom ▷ U = A.α X U U ≫ X ◁ u.hom := by
  change (A.tensorRight U).map (r.preimage _) = _
  rw [r.map_preimage]
  rfl

@[reassoc] theorem unitLeft_naturality {X Y : C} (f : X ⟶ Y) :
    U ◁ f ≫ (A.unitLeft iso u l Y).hom = (A.unitLeft iso u l X).hom ≫ f := by
  let := iso U U X
  apply l.map_injective
  change U ◁ (_ ≫ _) = U ◁ (_ ≫ _)
  apply (cancel_epi (A.α U U X)).mp
  rw [A.left_comp, A.left_comp, ← A.naturality_last_assoc, A.unitLeft_eq, A.unitLeft_eq_assoc,
    A.exchange]

@[reassoc] theorem unitRight_naturality {X Y : C} (f : X ⟶ Y) :
    f ▷ U ≫ (A.unitRight iso u r Y).hom = (A.unitRight iso u r X).hom ≫ f := by
  apply r.map_injective
  change (_ ≫ _) ▷ U = (_ ≫ _) ▷ U
  rw [A.right_comp, A.right_comp, A.unitRight_eq, A.unitRight_eq, A.naturality_first_assoc,
    Category.assoc, A.exchange]

include pent in
/-- The unitors defined by cancellation satisfy the triangle
`α X U Y ≫ X ◁ (λ Y).hom = (ρ X).hom ▷ Y`. -/
@[reassoc] theorem unit_triangle (X Y : C) :
    A.α X U Y ≫ X ◁ (A.unitLeft iso u l Y).hom = (A.unitRight iso u r X).hom ▷ Y := by
  let := iso X U Y
  exact A.triangle_of_contractions u.hom _ _ (pent Y)
    (A.unitLeft_eq iso u l Y) (A.unitRight_eq iso u r X).symm

include pent r in
/-- At `U`, the left unit constraint recovers the original multiplication. -/
theorem unitLeft_self : A.unitLeft iso u l U = u := by
  let := iso U U U
  apply Iso.ext
  apply l.map_injective
  exact (cancel_epi (A.α U U U)).mp
    ((A.unit_triangle iso pent u l r U U).trans (A.unitRight_eq iso u r U))

include pent l in
/-- At `U`, the right unit constraint also recovers the original multiplication. -/
theorem unitRight_self : A.unitRight iso u r U = u := by
  apply Iso.ext
  apply r.map_injective
  exact (A.unit_triangle iso pent u l r U U).symm.trans (A.unitLeft_eq iso u l U)

include iso pent l r in
/-- Associativity of the cancellable multiplication `u`, after cancelling
the common final arrow `u.hom`. -/
@[reassoc] theorem unit_associative : A.α U U U ≫ U ◁ u.hom = u.hom ▷ U := by
  rw [← A.unitRight_eq iso u r U, A.unitRight_self iso pent u l r]

/-- A coherent reassociation and a cancellable idempotent `U ⊗ U ≅ U`
determine a monoidal structure with the given tensor, morphism map and associator. -/
@[instance_reducible] def monoidalOfUnit : MonoidalCategory C where
  tensorObj := A.tensor
  whiskerLeft X _ _ f := X ◁ f
  whiskerRight f Y := f ▷ Y
  tensorHom f g := A.map f g
  tensorUnit := U
  associator X Y Z := by let := iso X Y Z; exact asIso (A.α X Y Z)
  leftUnitor := A.unitLeft iso u l
  rightUnitor := A.unitRight iso u r
  tensorHom_def f g := by
    change _ = A.map f (𝟙 _) ≫ A.map (𝟙 _) g
    rw [A.map_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id := A.map_id
  tensorHom_comp_tensorHom := A.map_comp
  whiskerLeft_id := A.map_id
  id_whiskerRight := A.map_id
  associator_naturality := A.naturality
  leftUnitor_naturality := A.unitLeft_naturality iso u l
  rightUnitor_naturality := A.unitRight_naturality iso u r
  pentagon W X Y Z := pent Z W X Y
  triangle := A.unit_triangle iso pent u l r

end CatLib.TensorReassociation
