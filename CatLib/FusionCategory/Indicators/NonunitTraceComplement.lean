/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:49:34 +08:00
-/
module

public import CatLib.FusionCategory.Center.CounitSection
public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.TensorCategory.Sphericalization.SignedTrace

/-! # Isolating the nonunit part of an induced inverse twist trace -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k]
  {D : Type*} [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]

/-- The counit section contributes zero to the inverse twist trace of any
induced nonunit simple. Thus its complementary summand carries the full trace. -/
theorem induction_inverseTrace_complement [RigidCategory (Center D)]
    (p : PivotalStructure D) (r : RibbonStructure (Center D))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (x : SimpleClass D) (hx : x ≠ fusionUnitClass k) :
    let Z := centralInductionObj k x.rep
    let π := endCounit k x.rep ≫ endCounitSection k x.rep
    (r.trace (r.θ.inv.app Z)).asHom.f = (leftQuantumTrace ((𝟙 _ - π) ≫ centerDrinfeld Z)).asHom := by
  classical
  intro Z π
  let q : inductionEnd x.rep ⟶ (doubleDual D).obj (inductionEnd x.rep) := centerDrinfeld Z
  have : Simple (x.repᘁ : D) := simple_rightDual k _
  have hx' : SimpleClass.of (x.repᘁ : D) ≠ fusionUnitClass k := by
    change fusionDualClass k x ≠ fusionUnitClass k
    have unit : fusionDualClass k (fusionUnitClass (C:=D) k) = fusionUnitClass k := by
      apply (simpleFusionMatrix_linearIndependent k).injective
      rw [simpleFusionMatrix_dual,simpleFusionMatrix_unit,Matrix.transpose_one]
    rw [←unit]
    exact (fusionDualClass_involutive k).injective.ne hx
  have zero : leftQuantumTrace (π ≫ q) = 0 := by
    change leftQuantumTrace ((endCounit k _ ≫ endCounitSection k _) ≫ q) = 0
    rw [Category.assoc, leftQuantumTrace_cyclic, Category.assoc]
    exact endCounitSection_trace_zero k _ hx'
  erw [forget_inverseTwist_trace p r ht, Preadditive.sub_comp, Category.id_comp]
  change (leftQuantumTrace q).asHom = (leftQuantumTrace (q - π ≫ q)).asHom
  have add (f g : inductionEnd x.rep ⟶ (doubleDual D).obj (inductionEnd x.rep)) :
      (leftQuantumTrace (f - g)).asHom = (leftQuantumTrace f).asHom - (leftQuantumTrace g).asHom := by
    have w : (f - g) ▷ ((inductionEnd x.rep)ᘁ : D) =
        f ▷ ((inductionEnd x.rep)ᘁ : D) - g ▷ ((inductionEnd x.rep)ᘁ : D) :=
      (tensorRight ((inductionEnd x.rep)ᘁ : D)).map_sub (f := f) (g := g)
    simp [leftQuantumTrace, w, Preadditive.sub_comp, Preadditive.comp_sub]
  rw [add, zero]
  exact (sub_zero _).symm

end CatLib.FusionCenter
