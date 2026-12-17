/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:13:01 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TwistedLocalDegree
public import CatLib.TensorCategory.Deequivariantization.TwistAction
public import CatLib.TensorCategory.Condensation.AlgebraIso

/-! # The crossed hexagons of homogeneous algebra modules

Precomposing with the two successive relative tensor quotient maps reduces
the diagrams to the ordinary braiding hexagons in the ambient category.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory BraidedCategory Limits RightModules CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C G : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Group G]
    (A : Mon C) (ρ : G →* End A) [IsCommMonObj A.X] [HasCoequalizers C]
    [∀ U : C, PreservesColimitsOfSize.{0,0} (tensorLeft U)]
    [∀ U : C, PreservesColimitsOfSize.{0,0} (tensorRight U)]

local notation "D" => RightModules A.X
local notation "U" => Monad.forget (rightModuleMonad A.X)
local instance : CentralMonObj A.X := braidedCentralMonObj A
local instance : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩


/-- Detect maps out of the left-associated triple tensor on carriers. -/
def leftTripleQuotient (M N P : D) := μ U M N ▷ P.A ≫ μ U (M ⊗ N) P

/-- Detect maps out of the right-associated triple tensor on carriers. -/
def rightTripleQuotient (M N P : D) := M.A ◁ μ U N P ≫ μ U M (N ⊗ P)

instance (M N P : D) : Epi (leftTripleQuotient A M N P) := by
  change Epi (μ U M N ▷ P.A ≫ μ U (M ⊗ N) P)
  rw [RightModules.forget_tensorator, RightModules.forget_tensorator]
  infer_instance

instance (M N P : D) : Epi (rightTripleQuotient A M N P) := by
  change Epi (M.A ◁ μ U N P ≫ μ U M (N ⊗ P))
  rw [RightModules.forget_tensorator, RightModules.forget_tensorator]
  infer_instance

@[reassoc] theorem leftTriple_associator (M N P : D) :
    leftTripleQuotient A M N P ≫ (α_ M N P).hom.f =
      (α_ M.A N.A P.A).hom ≫ rightTripleQuotient A M N P := by
  rw [leftTripleQuotient, Category.assoc]
  exact Functor.LaxMonoidal.associativity U M N P

@[reassoc] theorem rightTriple_associator (M N P : D) :
    rightTripleQuotient A M N P ≫ (α_ M N P).inv.f =
      (α_ M.A N.A P.A).inv ≫ leftTripleQuotient A M N P := by
  rw [rightTripleQuotient, Category.assoc]
  exact Functor.LaxMonoidal.associativity_inv U M N P

@[reassoc] theorem quotient_whiskerRight {M M' : D} (f : M ⟶ M') (N : D) :
    tensorQuotient M N ≫ (f ▷ N).f = f.f ▷ N.A ≫ tensorQuotient M' N := by
  have e := μ_natural_left U f N
  rw [RightModules.forget_tensorator, RightModules.forget_tensorator] at e
  exact e.symm

@[reassoc] theorem quotient_whiskerLeft (M : D) {N N' : D} (f : N ⟶ N') :
    tensorQuotient M N ≫ (M ◁ f).f = M.A ◁ f.f ≫ tensorQuotient M N' := by
  have e := μ_natural_right U M f
  rw [RightModules.forget_tensorator, RightModules.forget_tensorator] at e
  exact e.symm

variable (g : G) (M N P : RightModules A.X)

@[reassoc] theorem leftTriple_crossing (m : IsTwistedLocal A ρ g M) :
    leftTripleQuotient A M N P ≫ (twistedCrossing A ρ g M N m ▷ P).f =
      (β_ M.A N.A).hom ▷ P.A ≫ leftTripleQuotient A ((twist A ρ g).obj N) M P := by
  simp only [leftTripleQuotient, RightModules.forget_tensorator, Category.assoc]
  rw [quotient_whiskerRight, ← comp_whiskerRight_assoc, quotient_twistedCrossing A ρ g M N m,
    comp_whiskerRight_assoc]

@[reassoc] theorem rightTriple_crossing (n : IsTwistedLocal A ρ g N) :
    rightTripleQuotient A M N P ≫ (M ◁ twistedCrossing A ρ g N P n).f =
      M.A ◁ (β_ N.A P.A).hom ≫ rightTripleQuotient A M ((twist A ρ g).obj P) N := by
  simp only [rightTripleQuotient, RightModules.forget_tensorator, Category.assoc]
  rw [quotient_whiskerLeft, ← whiskerLeft_comp_assoc, quotient_twistedCrossing A ρ g N P n,
    whiskerLeft_comp_assoc]

@[reassoc] theorem rightTriple_crossingTensor (m : IsTwistedLocal A ρ g M) :
    rightTripleQuotient A M N P ≫ (twistedCrossing A ρ g M (N ⊗ P) m).f ≫
        ((twistTensorIso A ρ g N P).inv ▷ M).f =
      (β_ M.A (N.A ⊗ P.A)).hom ≫
        leftTripleQuotient A ((twist A ρ g).obj N) ((twist A ρ g).obj P) M := by
  simp only [rightTripleQuotient, leftTripleQuotient, Category.assoc, RightModules.forget_tensorator]
  erw [quotient_twistedCrossing_assoc A ρ g M (N ⊗ P) m, braiding_naturality_right_assoc,
    quotient_whiskerRight, ← comp_whiskerRight_assoc]
  have eq : tensorQuotient N P ≫ (twistTensorIso A ρ g N P).inv.f =
      tensorQuotient ((twist A ρ g).obj N) ((twist A ρ g).obj P) := by
    have hom : tensorQuotient ((twist A ρ g).obj N) ((twist A ρ g).obj P) ≫
        (twistTensorIso A ρ g N P).hom.f = tensorQuotient N P := quotient_twistTensorIso A ρ g N P
    rw [← hom, Category.assoc]
    exact (congrArg (tensorQuotient _ _ ≫ ·) (congrArg Monad.Algebra.Hom.f
      (twistTensorIso A ρ g N P).hom_inv_id)).trans (Category.comp_id _)
  rw [eq]
  rfl

/-- Moving a homogeneous module across two modules uses the tensorator
of its degree action. -/
theorem twistedCrossing_forward (m : IsTwistedLocal A ρ g M) :
    (α_ M N P).hom ≫ twistedCrossing A ρ g M (N ⊗ P) m ≫
        (twistTensorIso A ρ g N P).inv ▷ M ≫ (α_ _ _ _).hom =
      twistedCrossing A ρ g M N m ▷ P ≫ (α_ _ _ _).hom ≫
        (twist A ρ g).obj N ◁ twistedCrossing A ρ g M P m := by
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (leftTripleQuotient A M N P)).mp
  change _ ≫ (α_ M N P).hom.f ≫ _ ≫ _ ≫ _ = _ ≫ (twistedCrossing A ρ g M N m ▷ P).f ≫ _ ≫ _
  erw [leftTriple_associator_assoc, rightTriple_crossingTensor_assoc,
    leftTriple_associator, leftTriple_crossing_assoc, leftTriple_associator_assoc, rightTriple_crossing,
    hexagon_forward_assoc]
  rfl

/-- The product of the degrees appears in the reverse crossed hexagon. -/
theorem twistedCrossing_reverse {h : G} (m : IsTwistedLocal A ρ g M) (n : IsTwistedLocal A ρ h N) :
    (α_ M N P).inv ≫ twistedCrossing A ρ (g*h) (M ⊗ N) P (isTwistedLocal_tensor A ρ m n) ≫
        (twistMul A ρ g h P).hom ▷ (M ⊗ N) ≫ (α_ _ _ _).inv =
      M ◁ twistedCrossing A ρ h N P n ≫ (α_ _ _ _).inv ≫
        twistedCrossing A ρ g M ((twist A ρ h).obj P) m ▷ N := by
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (rightTripleQuotient A M N P)).mp
  change _ ≫ (α_ M N P).inv.f ≫ _ ≫ _ ≫ _ = _ ≫ (M ◁ twistedCrossing A ρ h N P n).f ≫ _ ≫ _
  erw [rightTriple_associator_assoc, rightTriple_crossing_assoc, rightTriple_associator_assoc,
    leftTriple_crossing]
  conv_lhs => simp only [leftTripleQuotient, RightModules.forget_tensorator, Category.assoc]
  erw [quotient_twistedCrossing_assoc A ρ (g*h) (M ⊗ N) P (isTwistedLocal_tensor A ρ m n),
    braiding_naturality_left_assoc, quotient_whiskerRight_assoc]
  have idmap : (twistMul A ρ g h P).hom.f = 𝟙 P.A := rfl
  erw [idmap, id_whiskerRight, Category.id_comp]
  have eq := rightTriple_associator A ((twist A ρ g).obj ((twist A ρ h).obj P)) M N
  simp only [rightTripleQuotient, RightModules.forget_tensorator, Category.assoc] at eq
  erw [eq, hexagon_reverse_assoc]
  rfl

end CatLib.GaloisAlgebra
