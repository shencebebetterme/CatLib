/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:21:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SchurIntertwiners
public import CatLib.RepresentationTheory.InvariantTensors

/-! # The invariant-tensor description of Schur functors (EGNO §9.11)

For the partition `shape m n` and its irreducible module `rep k m n`, the
Young summand represents the functor
`Y ↦ (π ⊗ Hom(Y, X^⊗(mn)))^S`. Thus it realizes `(π ⊗ X^⊗(mn))^S` in the
category, with precisely the diagonal action of EGNO. Both naturalities
are included, and no basis or copower choices enter this description.
-/

@[expose] public section
noncomputable section
namespace CatLib.RectangularTableau
open CategoryTheory Limits AlternatingPower TensorPermutation
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [CharZero k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [SymmetricCategory C] (m n : ℕ)

/-- The self-duality is chosen just once per rectangle. -/
def selfDual : (rep k m n).Equiv (rep k m n).dual :=
  (self_dual (rep k m n)).some

/-- The diagonal action on a tensor product, followed by invariants. -/
abbrev diagonalInvariants {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W) :=
  (ρ.tprod σ).invariants

/-- Invariant tensors in the functor of points. -/
abbrev invariants (X Y : C) :=
  diagonalInvariants (rep k m n) (points k m n X Y)

/-- The universal property of the Schur functor with EGNO's convention. -/
def invariantsHom (X Y : C) :
    invariants k m n X Y ≃ₗ[k] (Y ⟶ (schur k m n).obj X) :=
  InvariantTensors.equiv (points k m n X Y) (selfDual k m n) ≪≫ₗ
    (homIntertwiners k m n X Y).symm

theorem invariantsHom_ι (X Y : C) (t : invariants k m n X Y) :
    invariantsHom k m n X Y t ≫ image.ι (project k m n X) =
    InvariantTensors.equiv (points k m n X Y) (selfDual k m n) t ⟨_,projector_mem k m n⟩ :=
  evaluate_ι k m n X Y _

variable {X Y Z : C}

/-- Precompose the points of the tensor power. -/
def pre (X : C) (f : Z ⟶ Y) :
    (points k m n X Y).IntertwiningMap (points k m n X Z) where
  toLinearMap := Linear.leftComp k _ f
  isIntertwining' g := by
    ext u
    simp only [LinearMap.comp_apply, points, MonoidHom.coe_mk, OneHom.coe_mk,
      Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc]

/-- Postcompose the points of the tensor power. -/
def post (Y : C) (f : X ⟶ Z) :
    (points k m n X Y).IntertwiningMap (points k m n Z Y) where
  toLinearMap := Linear.rightComp k _ (map f (m*n))
  isIntertwining' g := by
    ext u
    simp only [LinearMap.comp_apply, points, MonoidHom.coe_mk, OneHom.coe_mk,
      Linear.rightComp_apply, Category.assoc, action_natural]

theorem invariantsHom_pre (f : Z ⟶ Y) (t : invariants k m n X Y) :
    invariantsHom k m n X Z
      (InvariantTensors.map ((pre k m n X f).lTensor (rep k m n)) t) =
      f ≫ invariantsHom k m n X Y t := by
  apply (cancel_mono (image.ι (project k m n X))).mp
  rw [Category.assoc, invariantsHom_ι, invariantsHom_ι, InvariantTensors.natural]
  rfl

theorem invariantsHom_post (f : X ⟶ Z) (t : invariants k m n X Y) :
    invariantsHom k m n Z Y
      (InvariantTensors.map ((post k m n Y f).lTensor (rep k m n)) t) =
      invariantsHom k m n X Y t ≫ (schur k m n).map f := by
  apply (cancel_mono (image.ι (project k m n Z))).mp
  rw [Category.assoc, show (schur k m n).map f = schurMap k m n f from rfl, schurMap_ι,
    ← Category.assoc, invariantsHom_ι, invariantsHom_ι, InvariantTensors.natural]
  rfl

end CatLib.RectangularTableau
