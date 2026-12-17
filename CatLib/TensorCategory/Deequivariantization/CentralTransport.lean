/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:56:12 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.TwistAction
public import CatLib.TensorCategory.Deequivariantization.GaloisFunctor

/-! # Transporting commutative algebras into the center

Given a braided functor `J : D ⥤ Z(C)`, the algebra `U J(A)` carries its
specified central structure. Any family of algebra automorphisms of `A`
acts centrally on `U J(A)`, since their images are morphisms in `Z(C)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory MonObj
open scoped Obj
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [BraidedCategory D] (J : D ⥤ Center C) [J.Braided]
  (A : Mon D) [IsCommMonObj A.X]

local notation "U" => (J ⋙ Center.forget C)
local notation "R" => (J.obj A.X)

/-- The underlying algebra of a commutative algebra mapped into `Z(C)`.
This instance uses the monoid structure of the composite functor itself. -/
@[instance_reducible] def mapCentralStructure : CentralMonObj ((U).mapMon.obj A).X where
  half := (R).2
  one X := by
    change ((𝟙 _ ≫ (Functor.LaxMonoidal.ε J).f) ≫ (J.map η[A.X]).f) ▷ X ≫
      ((R).2.β X).hom = _ ≫ X ◁ ((𝟙 _ ≫ (Functor.LaxMonoidal.ε J).f) ≫ (J.map η[A.X]).f)
    rw [Category.id_comp]
    exact η[(R)].comm X
  mul X := by
    let m := (Functor.LaxMonoidal.μ J A.X A.X).f
    change ((𝟙 _ ≫ m) ≫ (J.map μ[A.X]).f) ▷ X ≫ ((R).2.β X).hom =
      _ ≫ X ◁ ((𝟙 _ ≫ m) ≫ (J.map μ[A.X]).f)
    rw [Category.id_comp]
    exact μ[(R)].comm X
  comm := by
    let m := (Functor.LaxMonoidal.μ J A.X A.X).f
    change _ ≫ ((𝟙 _ ≫ m) ≫ (J.map μ[A.X]).f) = (𝟙 _ ≫ m) ≫ (J.map μ[A.X]).f
    rw [Category.id_comp]
    exact congrArg Center.Hom.f (IsCommMonObj.mul_comm (R))

/-- Any action on `A` induces a central action on `U J(A)`. -/
theorem mapAction_central {G : Type*} [Group G] (ρ : G →* End A) :
    letI := mapCentralStructure J A
    IsCentralAction ((U).mapMon.obj A) (mapAction (U) A ρ) :=
  letI := mapCentralStructure J A
  ⟨fun g X => (J.map (actHom A ρ g)).comm X⟩

end CatLib.GaloisAlgebra
