/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 07:16:44 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.SimpleAdjunction
public import CatLib.TensorCategory.Module.TensorFunctorReconstruction
public import CatLib.TensorCategory.Module.FullCenterAlgebra
public import CatLib.FusionCategory.Center.CounitSection
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.RelativeInductionWeight

/-! # The canonical algebra of a Drinfeld center

For `U : Z(C) → C` with right adjoint `I`, the canonical algebra
`L = I(𝟙)` is the internal endomorphism algebra of the unit for the
action `Z ⊙ V = U(Z) ⊗ V`. In a split fusion category central induction
has split epic counit. The resulting comparison sends `V` to `I(V)`
as a right `L`-module. See DMNO, *The Witt group of non-degenerate
braided fusion categories*, §§3.3–4.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits MonObj
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

/-- The canonical center action is `Z ⊙ V = U(Z) ⊗ V`. -/
instance forgetfulAction : MonoidalLeftAction (Center C) C := TensorFunctor.leftAction (Center.forget C)

/-- Every map `U(Z) → 𝟙` is central for the tensor unit algebra. -/
theorem centralMap_unit (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) : IsCentralMap (𝟙_ C) Z f := by
  change f ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = (Z.2.β (𝟙_ C)).hom ≫ (𝟙_ C) ◁ f ≫ (λ_ (𝟙_ C)).hom
  rw [HalfBraiding.β_unit_hom, leftUnitor_naturality, Category.assoc, Iso.inv_hom_id_assoc]
  monoidal

/-- Central induction of the tensor unit represents the full center
of the trivial algebra, with universal map `U I(𝟙) → 𝟙` the counit. -/
def unitFullCenter : FullCenter (𝟙_ C) where
  obj := I.obj (𝟙_ C)
  map := a.counit.app _
  central := centralMap_unit _ _
  lift {Z} z _ := a.homEquiv Z _ z
  fac {Z} z _ := (a.homEquiv Z _).symm_apply_apply z
  hom_ext {Z} _ _ h := (a.homEquiv Z _).symm.injective h

/-- The multiplication on `I(𝟙)` transposes
`U(I𝟙 ⊗ I𝟙) → 𝟙 ⊗ 𝟙 → 𝟙` using the two counits. -/
theorem inducedUnit_mul_counit :
    (μ[(TensorFunctor.inducedUnitAlgebra a).X]).f ≫ a.counit.app (𝟙_ C) =
      (a.counit.app (𝟙_ C) ⊗ₘ a.counit.app (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by
  let h := TensorFunctor.unitInternalHom a (𝟙_ C)
  let A := I.obj (𝟙_ C)
  let e := a.counit.app (𝟙_ C)
  apply (cancel_epi (ρ_ (A.1 ⊗ A.1)).hom).mp
  have t := ModuleInternalHom.composition_eval h h h
  rw [TensorFunctor.unitInternalHom_eval] at t
  change (ModuleInternalHom.composition h h h).f ▷ (𝟙_ C) ≫ (ρ_ A.1).hom ≫ e =
    _ ≫ A.1 ◁ ((ρ_ A.1).hom ≫ e) ≫ (ρ_ A.1).hom ≫ e at t
  rw [rightUnitor_naturality_assoc] at t
  change (ρ_ _).hom ≫ (ModuleInternalHom.composition h h h).f ≫ e = _
  rw [t]
  change (𝟙 (A.1 ⊗ A.1) ▷ (𝟙_ C) ≫ (α_ A.1 A.1 (𝟙_ C)).hom) ≫
      A.1 ◁ ((ρ_ A.1).hom ≫ e) ≫ (ρ_ A.1).hom ≫ e =
    (ρ_ _).hom ≫ (e ⊗ₘ e) ≫ (λ_ _).hom
  simp only [id_whiskerRight, Category.id_comp, whiskerLeft_comp, MonoidalCategory.tensorHom_def', Category.assoc]
  monoidal

/-- The internal End algebra of the tensor unit is commutative for the
braiding of `Z(C)`. -/
instance : IsCommMonObj (TensorFunctor.inducedUnitAlgebra a).X where
  mul_comm := by
    apply (a.homEquiv _ _).symm.injective
    let A := I.obj (𝟙_ C)
    let e := a.counit.app (𝟙_ C)
    change ((A.2.β A.1).hom ≫ (μ[(TensorFunctor.inducedUnitAlgebra a).X]).f) ≫ e =
      (μ[(TensorFunctor.inducedUnitAlgebra a).X]).f ≫ e
    rw [Category.assoc, inducedUnit_mul_counit]
    exact (FullCenter.product_crossing (centralMap_unit A e) e).symm

section Fusion
variable (k : Type*) [Field k] [IsAlgClosed k] {B : Type*} [Category* B] [FusionCategory k B]

/-- Each counit `U I(V) → V` splits by the summand of the induction
end indexed by the tensor unit. -/
instance centralInductionCounitSplitEpi (V : B) :
    IsSplitEpi ((FusionCategory.centralInductionAdjunction k B).counit.app V) := by
  classical
  let := FiniteAbelianCategory.finite_simples (k := k) (C := B)
  let := Fintype.ofFinite (SimpleClass B)
  have w : (FusionCategory.centralInductionAdjunction k B).counit.app V = endCounit k V := by
    change 𝟙 _ ≫ endCounit k V = _
    simp
  rw [w]
  exact IsSplitEpi.mk' ⟨endCounitSection k V, endCounitSection_counit k V⟩

variable (B)
/-- The canonical commutative algebra of `Z(B)` has carrier `I_B(𝟙_B)`. -/
abbrev canonicalAlgebra : Mon (Center B) :=
  TensorFunctor.inducedUnitAlgebra (FusionCategory.centralInductionAdjunction k B)

/-- Central induction gives a module equivalence `B ≃ Z(B)_{I(𝟙)}`
for a fusion category over any algebraically closed field. -/
def canonicalAlgebraModules :
    ModuleEquivalence (Center B) B (RightModules (canonicalAlgebra k B).X) := by
  letI := centerRigid (C := B)
  exact TensorFunctor.inducedUnitModules (FusionCategory.centralInductionAdjunction k B)
    (IsMultifusionCategory.semisimple (k := k))

/-- Connectedness of the canonical algebra follows from
`Hom_{Z(B)}(𝟙,I𝟙) ≅ Hom_B(𝟙,𝟙) ≅ k`. -/
theorem canonicalAlgebra_connected : Module.finrank k (𝟙_ (Center B) ⟶ (canonicalAlgebra k B).X) = 1 := by
  classical
  let := FusionCategory.simpleUnit (C := B) k
  let a := FusionCategory.centralInductionAdjunction k B
  let X := 𝟙_ (Center B)
  let : Simple ((Center.forget B).obj X) := inferInstanceAs (Simple (𝟙_ B))
  exact (LinearAdjunction.finrank_hom_simple k (X := X) (Y := 𝟙_ B) a).trans
    (ite_eq_left ⟨Iso.refl _⟩)

/-- The underlying canonical algebra has `FPdim(U I(𝟙)) = FPdim(B)`,
including in positive characteristic. -/
theorem canonicalAlgebra_underlyingFPDim :
    fusionFPDim k (canonicalAlgebra k B).X.1 = fusionGlobalFPDim (C := B) k := by
  classical
  let := FiniteAbelianCategory.finite_simples (C := B) (k := k)
  let := Fintype.ofFinite (SimpleClass B)
  change fusionFPDim k (centralInductionObj k (𝟙_ B)).1 = _
  rw [fpDim_centralInductionObj, fusionFPDim_unit, _root_.mul_one]

attribute [local instance] centerRigid

/-- Whenever the center is fusion the dimension identity holds
inside the center itself. -/
theorem canonicalAlgebra_dimension_of_isFusion [IsFusionCategory k (Center B)] :
    letI := FusionCategory.ofExisting k (Center B)
    fusionFPDim k (canonicalAlgebra k B).X ^ 2 = fusionGlobalFPDim (C := Center B) k := by
  let := FusionCategory.ofExisting k (Center B)
  rw [← fpDim_center_underlying, canonicalAlgebra_underlyingFPDim, globalFPDim_center_of_fusion]

/-- In characteristic zero the center is automatically fusion. -/
theorem canonicalAlgebra_dimension [CharZero k] : letI := FusionCategory.center k B;
    fusionFPDim k (canonicalAlgebra k B).X ^ 2 = fusionGlobalFPDim (C := Center B) k := by
  let := FusionCategory.center k B
  exact canonicalAlgebra_dimension_of_isFusion k B
end Fusion
end CatLib.FusionCenter
