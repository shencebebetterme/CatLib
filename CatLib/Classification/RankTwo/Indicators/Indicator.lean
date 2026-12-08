module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.CounitSection
public import CatLib.Classification.RankTwo.Center.InductionCenter
public import CatLib.TensorCategory.Sphericalization.SignedTrace

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false

export CatLib.FusionCenter
  (centerDrinfeld_block forget_inverseTwist_trace endCounit_trace_block
   induction_drinfeld_trace_sum)

export CatLib.FusionCenter
  (unitFamily unitFamily_app_unit unitFamily_app_other endCounitSection
   endCounitSection_counit endCounitSection_trace_zero)

section Induction
variable (k : Type*) [Field k] [IsAlgClosed k]
  {D : Type*} [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- In rank two, only the complement of the counit section can contribute to
the inverse twist trace of the induced nonunit simple. -/
theorem induction_inverseTrace_complement [RigidCategory (Center D)]
    (p : PivotalStructure D) (r : RibbonStructure (Center D))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) (h : Fintype.card (SimpleClass D) = 2)
    (x : SimpleClass D) (hx : x ≠ fusionUnitClass k) :
    let Z := centralInductionObj k x.rep
    let π := endCounit k x.rep ≫ endCounitSection k x.rep
    (r.trace (r.θ.inv.app Z)).asHom.f = (leftQuantumTrace ((𝟙 _ - π) ≫ centerDrinfeld Z)).asHom := by
  intro Z π
  let q : inductionEnd x.rep ⟶ (doubleDual D).obj (inductionEnd x.rep) := centerDrinfeld Z
  have : Simple (x.repᘁ : D) := simple_rightDual k _
  have hx' : SimpleClass.of (x.repᘁ : D) ≠ fusionUnitClass k := by
    change fusionDualClass k x ≠ fusionUnitClass k
    rwa [dualClass_fixed k h]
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

end Induction

end CatLib.RankTwo
