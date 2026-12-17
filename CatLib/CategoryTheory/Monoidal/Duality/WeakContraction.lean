/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:32:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.WeakRigidity
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Recovering exact pairings from contractions of weak coevaluations -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
set_option backward.isDefEq.respectTransparency false

namespace WeakRigidity
variable (W : WeakRigidity C) (X : C)
local notation "D" => W.dual.functor.obj (Opposite.op X)
local notation "c" => weakCoevaluation (W.represents X)

/-- Inserting an endomorphism on the right leg of the weak cup detects it by
corepresentability. -/
theorem cup_right_injective : Function.Injective (fun f : D ⟶ D => c ≫ X ◁ f) := by
  have eqn (f : D ⟶ D) : (W.represents X).homEquiv f = c ≫ X ◁ f := by
    simpa [weakCoevaluation, weakDualFunctor] using (W.represents X).homEquiv_comp f (𝟙 D)
  intro f g h
  exact (W.represents X).homEquiv.injective (by simpa only [eqn] using h)

/-- An endomorphism on the left leg of the weak cup is detected by faithfulness
of the contravariant duality functor. -/
theorem cup_left_injective : Function.Injective (fun f : X ⟶ X => c ≫ f ▷ D) := by
  have eqn (f : X ⟶ X) : (W.represents X).homEquiv (W.dual.functor.map f.op) =
      c ≫ f ▷ D := by simpa [weakCoevaluation] using W.natural f (𝟙 D)
  intro f g h
  apply Quiver.Hom.op_inj
  apply W.dual.functor.map_injective
  exact (W.represents X).homEquiv.injective (by simpa only [eqn] using h)

/-- Contracting two weak cups along the adjacent middle legs with `e` recovers
a single cup. This is the identity obtained by sewing two identity morphisms. -/
def ContractsCup (e : D ⊗ X ⟶ 𝟙_ C) : Prop :=
  (𝟙 (𝟙_ C) ⊗≫ (c ⊗ₘ c) ⊗≫ X ◁ (e ▷ D) ⊗≫ 𝟙 (X ⊗ D)) = c

/-- One contraction identity implies both snake identities. The two ways of
ordering the cups give the same double-cup diagram; cancellation uses weak duality. -/
@[instance_reducible] def exactPairingOfContractsCup (e : D ⊗ X ⟶ 𝟙_ C) (h : W.ContractsCup X e) :
    ExactPairing X D := by
  let f : X ⟶ X := 𝟙 X ⊗≫ c ▷ X ⊗≫ X ◁ e ⊗≫ 𝟙 X
  let g : D ⟶ D := 𝟙 D ⊗≫ D ◁ c ⊗≫ e ▷ D ⊗≫ 𝟙 D
  have hf : f = 𝟙 X := by
    apply W.cup_left_injective X
    calc
      c ≫ f ▷ D = 𝟙 (𝟙_ C) ⊗≫ (c ⊗ₘ c) ⊗≫ X ◁ (e ▷ D) ⊗≫ 𝟙 (X ⊗ D) := by
        dsimp [f]; rw [tensorHom_def']; monoidal
      _ = c ≫ (𝟙 X) ▷ D := by simpa [ContractsCup] using h
  have hg : g = 𝟙 D := by
    apply W.cup_right_injective X
    calc
      c ≫ X ◁ g = 𝟙 (𝟙_ C) ⊗≫ (c ⊗ₘ c) ⊗≫ X ◁ (e ▷ D) ⊗≫ 𝟙 (X ⊗ D) := by
        dsimp [g]; rw [MonoidalCategory.tensorHom_def]; monoidal
      _ = c ≫ X ◁ 𝟙 D := by simpa [ContractsCup] using h
  refine ⟨c, e, ?_, ?_⟩
  · calc
      _ = (ρ_ D).hom ≫ g ≫ (λ_ D).inv := by dsimp [g]; monoidal
      _ = _ := by simp [hg]
  · calc
      _ = (λ_ X).hom ≫ f ≫ (ρ_ X).inv := by dsimp [f]; monoidal
      _ = _ := by simp [hf]

/-- Sewing two endomorphism blocks using `e` contracts the two adjacent
middle factors. -/
def contractBlocks (e : D ⊗ X ⟶ 𝟙_ C) (u v : 𝟙_ C ⟶ X ⊗ D) : 𝟙_ C ⟶ X ⊗ D :=
  𝟙 (𝟙_ C) ⊗≫ (u ⊗ₘ v) ⊗≫ X ◁ (e ▷ D) ⊗≫ 𝟙 (X ⊗ D)

/-- Agreement of contraction with composition on the represented two-point
blocks implies the double-cup identity by sewing the identity to itself. -/
theorem contractsCup_of_composition (e : D ⊗ X ⟶ 𝟙_ C)
    (sewing : ∀ f g : D ⟶ D, W.contractBlocks X e ((W.represents X).homEquiv f)
        ((W.represents X).homEquiv g) = (W.represents X).homEquiv (f ≫ g)) :
    W.ContractsCup X e := by
  simpa [ContractsCup, contractBlocks, weakCoevaluation] using sewing (𝟙 D) (𝟙 D)

/-- Project the first two factors of `D ⊗ X ⊗ D` to the tensor unit
using `p`. This is the projected unit-channel endomorphism of the dual. -/
def projectedCup (p : D ⊗ X ⟶ 𝟙_ C) : D ⟶ D :=
  𝟙 D ⊗≫ D ◁ c ⊗≫ p ▷ D ⊗≫ 𝟙 D

/-- An evaluation contracts the double cup precisely when its projection on
the weak dual is normalized to the identity. -/
theorem contractsCup_iff_projectedCup (e : D ⊗ X ⟶ 𝟙_ C) :
    W.ContractsCup X e ↔ W.projectedCup X e = 𝟙 D := by
  have eqn : c ≫ X ◁ W.projectedCup X e = W.contractBlocks X e c c := by
    dsimp [projectedCup, contractBlocks]; rw [MonoidalCategory.tensorHom_def]; monoidal
  change W.contractBlocks X e c c = c ↔ _
  rw [← eqn]
  constructor
  · intro h
    exact W.cup_right_injective X (by simpa using h)
  · intro h
    simp [h]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- On one-dimensional evaluation and endomorphism spaces, a nonzero unit
projection `p` can be normalized to an evaluation precisely when its projected
cup is nonzero. This is the simple-object test of BK 5.3.13. -/
theorem exists_contraction_iff_projectedCup_ne_zero (p : D ⊗ X ⟶ 𝟙_ C) (hp : p ≠ 0)
    (dimEval : Module.finrank k (D ⊗ X ⟶ 𝟙_ C) = 1)
    (dimEnd : Module.finrank k (D ⟶ D) = 1) (hid : 𝟙 D ≠ 0) :
    (∃ e, W.ContractsCup X e) ↔ W.projectedCup X p ≠ 0 := by
  have scale (a : k) : W.projectedCup X (a • p) = a • W.projectedCup X p := by
    simp [projectedCup, monoidalComp, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul]
  constructor
  · rintro ⟨e, he⟩ hz
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one dimEval hp e
    exact hid (by rw [← (W.contractsCup_iff_projectedCup X _).mp he, scale, hz, smul_zero])
  · intro hx
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one dimEnd hx (𝟙 D)
    exact ⟨a • p, (W.contractsCup_iff_projectedCup X _).mpr ((scale a).trans ha)⟩

end WeakRigidity

variable {A : Type*} [Category* A] [Abelian A] [MonoidalCategory A] [MonoidalPreadditive A]
  [BraidedCategory A]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- If the sewing contractions recover the weak cup on every simple label,
the induced pairings on simples extend over their finite biproducts to give rigidity. -/
@[instance_reducible] def rigidOfSimpleCupContractions (W : WeakRigidity A)
    (semisimple : ∀ Y : A, IsFiniteSemisimple Y)
    (sews : ∀ S : A, Simple S → ∃ e, W.ContractsCup S e) : RigidCategory A := by
  let dual (Y : A) : Nonempty (HasRightDual Y) := by
    obtain ⟨n, V, hV, ⟨i⟩⟩ := semisimple Y
    let (j : Fin n) : HasRightDual (V j) :=
      { rightDual := _, exact := W.exactPairingOfContractsCup (V j) _ (sews _ (hV j)).choose_spec }
    exact ⟨hasRightDualOfBiproduct V i⟩
  letI : RightRigidCategory A := { rightDual := fun Y => (dual Y).some }
  exact BraidedCategory.rigidCategoryOfRightRigidCategory

/-- In particular, restriction of a sewing contraction to each simple label
makes the category rigid when its action on represented blocks is composition. -/
@[instance_reducible] def rigidOfCompositionSewing (W : WeakRigidity A)
    (semisimple : ∀ Y : A, IsFiniteSemisimple Y)
    (sews : ∀ S : A, Simple S → ∃ e, ∀ f g : W.dual.functor.obj (.op S) ⟶ W.dual.functor.obj (.op S),
      W.contractBlocks S e ((W.represents S).homEquiv f) ((W.represents S).homEquiv g) =
        (W.represents S).homEquiv (f ≫ g)) : RigidCategory A :=
  rigidOfSimpleCupContractions W semisimple fun S hS =>
    (sews S hS).imp fun _ h => W.contractsCup_of_composition S _ h

end CatLib
