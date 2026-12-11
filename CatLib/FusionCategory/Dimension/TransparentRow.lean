module

public import CatLib.FusionCategory.Dimension.CategoricalAmbient
public import CatLib.Modular.NormalizedRibbon

/-! # The dimension-weighted Hopf link outside the Müger center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedFusionTrace
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  (r : RibbonStructure C) [Fintype (SimpleClass C)]

/-- For any ribbon structure the dimension-weighted row of a nontransparent
simple vanishes. The category can have a nontrivial symmetric center. -/
theorem ribbonRowSum_of_not_transparent (i : SimpleClass C) (outside : ¬ ∀ Y, Centralizes i.rep Y) :
    ∑ j : SimpleClass C, ribbonSimpleDimensionOver k r j * (r.sMatrix k i j / ribbonSimpleDimensionOver k r i) = 0 := by
  let p := r.toBraidingTwist.toPivotal
  let d := ribbonSimpleDimensionOver k r
  let S : ClosedSimpleClasses k C := ⊤
  have vanish := S.weightedColumn_eq_zero_of_not_centralizes p.iso (V := i.rep) (by
    intro all
    apply outside
    intro Y
    exact (all ⟨Y,by rw [show S = ⊤ from rfl,ClosedSimpleClasses.property_top]; trivial⟩).symm)
  have norm (j : SimpleClass C) : squaredNormOfIso k (p.iso.app j.rep) = d j ^ 2 := by
    apply (squaredNorm_of_balanced k (s := p.iso.app j.rep) ?_).trans
    · rw [show d j = pivotalDimension k p j.rep from ribbonTrace_id_eq_pivotalDimension k r _]
      rfl
    · exact (r.isSpherical j.rep).trans (congrArg leftQuantumTrace
        (pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) j.rep))
  have link (j : SimpleClass C) : r.sMatrix k i j = d j * d i * normalizedS k p.iso j.rep i.rep := by
    rw [r.sMatrix_comm k i j]
    change quantumDimension k ((doubleBraiding j.rep i.rep).hom ≫ p.iso.hom.app (j.rep ⊗ i.rep)) = _
    rw [p.tensor]
    have dim (l : SimpleClass C) : rightDim k p.iso l.rep = d l :=
      (ribbonTrace_id_eq_pivotalDimension k r l.rep).symm
    simpa only [dim,Iso.trans_hom,tensorIso_hom,Iso.app_hom,Category.assoc] using tensorComparison_link_trace k p.iso j.rep i.rep
  change ∑ j : SimpleClass C, d j * (r.sMatrix k i j / d i) = 0
  refine Eq.trans ?_ vanish
  unfold ClosedSimpleClasses.weightedColumn
  refine (Fintype.sum_equiv (ClosedSimpleClasses.topLabelEquiv (k := k) (C := C)) _ _ ?_).symm
  intro j
  change squaredNormOfIso k (p.iso.app j.val.rep) * _ = d j.val * (r.sMatrix k i j.val / d i)
  rw [norm,link]
  field_simp [show d i ≠ 0 from ribbonDimension_ne_zero_over k r i]

end CatLib.FusionCenter
