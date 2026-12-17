/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:00:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BimoduleInvariants
public import CatLib.FusionCategory.Frobenius.IndColumns
public import CatLib.FusionCategory.Frobenius.IndRotation
public import CatLib.FusionCategory.Frobenius.InvariantFiniteness
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Multiplicity spaces as modules over the enveloping ring

Use the two outside actions of the invariant algebra on bimodules over
the full braid algebra. Tensor products here are algebraic over ℂ.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory MonObj Limits Hochschild
open scoped IndTensor TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C] (X : C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "J" => Ind.yoneda (C := C)
local notation "D" => Bimod (Mon.mk (total X)) (Mon.mk (total X))

/-- The ordinary algebra of invariants as points of the ind-algebra. -/
abbrev scalarPoint : R →ₗ[ℂ] (𝟙_ (Ind C) ⟶ B) :=
  (columnsEquiv X (𝟙_ C)).toLinearMap

theorem scalarPoint_one : scalarPoint X 1 = η[B] := columnsEquiv_one X

theorem scalarPoint_mul (r s : R) :
    scalarPoint X (r * s) = invMul B (scalarPoint X r) (scalarPoint X s) := by
  rw [invMul, IndTensor.invariant_pair, Category.assoc]
  exact columnsEquiv_smul X r s

abbrev enveloping := R ⊗[ℂ] R

variable (M : Bimod (Mon.mk (total X)) (Mon.mk (total X)))

/-- The first copy of the invariant ring acts by the left action. -/
def leftRep : R →ₐ[ℂ] End M.X :=
  AlgHom.ofLinearMap
    { toFun := fun r => End.of (Invariant.left B M (scalarPoint X r))
      map_add' := fun r s => by rw [map_add, Invariant.left_add]; rfl
      map_smul' := fun t r => by rw [map_smul, Invariant.left_smul]; rfl }
    (by
      apply End.ext
      change Invariant.left B M (scalarPoint X 1) = 𝟙 M.X
      rw [scalarPoint_one, Invariant.left_one])
    (by
      intro r s
      apply End.ext
      change Invariant.left B M (scalarPoint X (r * s)) =
        Invariant.left B M (scalarPoint X s) ≫ Invariant.left B M (scalarPoint X r)
      rw [scalarPoint_mul, Invariant.left_mul])

/-- The second copy acts by the right action. -/
def rightRep : R →ₐ[ℂ] End M.X :=
  AlgHom.ofLinearMap
    { toFun := fun r => End.of (Invariant.right B M (scalarPoint X r))
      map_add' := fun r s => by rw [map_add, Invariant.right_add]; rfl
      map_smul' := fun t r => by rw [map_smul, Invariant.right_smul]; rfl }
    (by
      apply End.ext
      change Invariant.right B M (scalarPoint X 1) = 𝟙 M.X
      rw [scalarPoint_one, Invariant.right_one])
    (by
      intro r s
      apply End.ext
      change Invariant.right B M (scalarPoint X (r * s)) =
        Invariant.right B M (scalarPoint X s) ≫ Invariant.right B M (scalarPoint X r)
      rw [mul_comm r s, scalarPoint_mul, Invariant.right_mul])

/-- Joint action of both copies of R on the underlying object. -/
def outer : enveloping X →ₐ[ℂ] End M.X :=
  Algebra.TensorProduct.lift (leftRep X M) (rightRep X M)
    (fun r s => End.ext (Invariant.left_right B M (scalarPoint X r) (scalarPoint X s)).symm)

theorem outer_tmul (r s : R) : (outer X M (r ⊗ₜ[ℂ] s)).asHom =
    Invariant.right B M (scalarPoint X s) ≫ Invariant.left B M (scalarPoint X r) :=
  congrArg End.asHom (Algebra.TensorProduct.lift_tmul (leftRep X M) (rightRep X M) _ r s)

theorem outer_left (r : R) : (outer X M (r ⊗ₜ[ℂ] (1 : R))).asHom =
    Invariant.left B M (scalarPoint X r) := by
  rw [outer_tmul, scalarPoint_one, Invariant.right_one, Category.id_comp]

theorem outer_natural {P Q : D} (g : P ⟶ Q) (t : enveloping X) :
    (outer X P t).asHom ≫ g.hom = g.hom ≫ (outer X Q t).asHom := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add]
    exact (Preadditive.add_comp _ _ _ _ _ _).trans <|
      (congrArg₂ (· + ·) ha hb).trans (Preadditive.comp_add _ _ _ _ _ _).symm
  | tmul r s =>
    rw [outer_tmul, outer_tmul, Category.assoc, Invariant.left_natural, ← Category.assoc,
      Invariant.right_natural, Category.assoc]

/-- The multiplicity space with both outside actions. -/
@[instance_reducible] def outerModule (U : C) : Module (enveloping X) ((J).obj U ⟶ M.X) :=
  Module.compHom _ (outer X M).toRingHom

def multiplicity (U : C) : ModuleCat (enveloping X) :=
  letI := outerModule X M U
  ModuleCat.of _ ((J).obj U ⟶ M.X)

local notation "Reg" => Bimod.regular (Mon.mk (total X))

/-- Applying a left scalar to a regular column gives its original module action. -/
theorem regular_left (U : C) (r : R) (f : ColumnModule X U) :
    columnsEquiv X U (r • f) =
      columnsEquiv X U f ≫ (outer X Reg (r ⊗ₜ[ℂ] (1 : R))).asHom := by
  rw [outer_left, columnsEquiv_smul]
  erw [Invariant.comp_left B Reg (scalarPoint X r) (columnsEquiv X U f)]
  have e : IndTensor.leftUnitInv ((J).obj U) =
      (J).map (λ_ U).inv ≫ IndTensor.pair (𝟙 (IndTensor.unit C)) (𝟙 ((J).obj U)) := by
    rw [← Category.id_comp (IndTensor.leftUnitInv ((J).obj U)), IndTensor.leftUnitInv,
      IndTensor.comp_desc]
  change _ = IndTensor.leftUnitInv ((J).obj U) ≫
    IndTensor.push (scalarPoint X r) (columnsEquiv X U f) ≫ productMap X
  rw [e, Category.assoc, IndTensor.pair_push_assoc, Category.id_comp, Category.id_comp]
  rfl

/-- Proposition 2.3 starts the finite resolution over the enveloping ring. -/
theorem regular_finite (U : C) : Module.Finite (enveloping X) (multiplicity X Reg U) := by
  let := finite_columns_complex X U
  let i : R →+* enveloping X := Algebra.TensorProduct.includeLeftRingHom
  let := outerModule X Reg U
  let f : LinearMap («R» := R) (S := enveloping X) i (ColumnModule X U) ((J).obj U ⟶ (Reg).X) := by
    refine { toFun := fun g => columnsEquiv X U g
             map_add' := fun _ _ => map_add (columnsEquiv X U) _ _
             map_smul' := ?_ }
    intro r g
    exact regular_left X U r g
  exact Module.Finite.of_surjective («R» := R) (S := enveloping X) (σ := i) f (columnsEquiv X U).surjective

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
