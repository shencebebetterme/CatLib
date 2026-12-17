/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:30:45 +08:00
-/
module

public import CatLib.FusionCategory.Center.Balancing
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.TensorCategory.Ribbon.BalancedScalar

/-! # Inverse twist traces in a pivotal center

Closing the Drinfeld map `u = θ⁻¹ ≫ j` gives a sum over simple constituents
with weights `θᵢ⁻¹ * dᵢ`. The decomposition uses naturality of `u` and works
for any pivot `j`, including when the two pivotal dimensions differ.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [IsFusionCategory k (Center C)]

omit [IsAlgClosed k] in
/-- A comparison `f : Z ⟶ Zᘁᘁ` has the same scalar quantum trace after
forgetting the half-braiding. -/
theorem quantumDimension_center_forget {Z : Center C} (f : Z ⟶ (doubleDual (Center C)).obj Z) :
    quantumDimension k f = quantumDimension k f.f := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  apply smul_left_injective k (id_nonzero (𝟙_ C))
  exact (congrArg Center.Hom.f (quantumDimension_asHom k f)).symm.trans
    (quantumDimension_asHom k f.f)

/-- On a central simple `b`, closing the Drinfeld map gives
`θ_b⁻¹ * d(U b)`, where `U` forgets the half-braiding. -/
theorem centerDrinfeld_simple (p : PivotalStructure C) (b : SimpleClass (Center C)) :
    quantumDimension k (centerDrinfeld b.rep) =
      (balancedTwistScalar k (centerBraidingTwist p) b)⁻¹ * pivotalDimension k p b.rep.1 := by
  let t := centerBraidingTwist p
  have eq : (balancedTwistScalar k t b)⁻¹ • p.iso.hom.app b.rep.1 = centerDrinfeld b.rep := by
    have h := congrArg Center.Hom.f (balancedTwistScalar_inv_smul_id k t b)
    change (balancedTwistScalar k t b)⁻¹ • 𝟙 b.rep.1 = (t.θ.inv.app b.rep).f at h
    erw [← Category.id_comp (p.iso.hom.app _), ← Linear.smul_comp, h,
      ← centerTwistAut_induced p b.rep, ← Category.assoc, ← Center.comp_f,
      Iso.inv_hom_id_app, Center.id_f, Category.id_comp]
  rw [← eq]
  exact (quantumDimensionLinear k b.rep.1).map_smul _ _

/-- In a pivotal center, the trace of the inverse twist on `Z` is the sum
of `θ_b⁻¹ * d(U b)` with multiplicities `dim Hom(b, Z)`. -/
theorem center_inverseTwist_sum [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (Z : Center C) :
    (∑ b : SimpleClass (Center C), (Module.finrank k (b.rep ⟶ Z) : k) *
      ((balancedTwistScalar k (centerBraidingTwist p) b)⁻¹ * pivotalDimension k p b.rep.1)) =
        quantumDimension k (centerDrinfeld Z) := by
  have h := quantumDimension_natural_sum k (drinfeldNatIso (Center C)) Z
  change quantumDimension k (drinfeldIso Z).hom = ∑ b : SimpleClass (Center C),
    (Module.finrank k (b.rep ⟶ Z) : k) * quantumDimension k (drinfeldIso b.rep).hom at h
  simp_rw [quantumDimension_center_forget, centerDrinfeldIso_underlying, centerDrinfeld_simple k p] at h
  exact h.symm

/-- The inverse twist trace on central induction `I(V)` is the closed
Drinfeld map on the induction end. -/
theorem induction_inverseTwist_sum [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (V : C) :
    (∑ b : SimpleClass (Center C),
      (Module.finrank k (b.rep ⟶ centralInductionObj k V) : k) *
        ((balancedTwistScalar k (centerBraidingTwist p) b)⁻¹ * pivotalDimension k p b.rep.1)) =
          quantumDimension k (centerDrinfeld (centralInductionObj k V)) :=
  center_inverseTwist_sum k p _

end CatLib.FusionCenter
