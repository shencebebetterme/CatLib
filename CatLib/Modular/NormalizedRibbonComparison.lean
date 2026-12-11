module

public import CatLib.Modular.NormalizedChoices
public import CatLib.Modular.NormalizedRibbon

/-! # The nonspherical normalized matrix of a ribbon category (EGNO 8.19.3) -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.FusionCenter
open scoped Classical
namespace CatLib.BraidedFusionTrace
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (ψ : 𝟭 C ≅ doubleDual C) (r : RibbonStructure C)

/-- For any choice of the nonspherical comparison, the normalized matrix
equals the ribbon S-matrix divided entrywise by the two ribbon dimensions. -/
theorem normalizedS_eq_normalizedRibbonMatrix (i j : SimpleClass C) :
    normalizedS k ψ i.rep j.rep = normalizedRibbonMatrix k r i j := by
  let p := r.toBraidingTwist.toPivotal
  have dim (x : SimpleClass C) : ribbonSimpleDimensionOver k r x = rightDim k p.iso x.rep :=
    ribbonTrace_id_eq_pivotalDimension k r x.rep
  have eq := tensorComparison_link_trace_of_iso k ψ i.rep j.rep (p.iso.app i.rep) (p.iso.app j.rep)
  change quantumDimension k ((doubleBraiding i.rep j.rep).hom ≫
    (p.iso.hom.app i.rep ⊗ₘ p.iso.hom.app j.rep) ≫ (doubleDualTensor i.rep j.rep).hom) = _ at eq
  rw [← p.tensor] at eq
  change r.sMatrix k i j = rightDim k p.iso i.rep * rightDim k p.iso j.rep * normalizedS k ψ i.rep j.rep at eq
  change _ = r.sMatrix k i j / (ribbonSimpleDimensionOver k r i * ribbonSimpleDimensionOver k r j)
  rw [dim, dim, eq, eq_div_iff (mul_ne_zero (rightDim_ne_zero k p.iso i.rep) (rightDim_ne_zero k p.iso j.rep))]
  ring

/-- On a pre-modular category invertibility of the matrix of mixed traces
is equivalent to the usual modularity of the ribbon structure. -/
theorem normalizedS_isUnit_iff_modular [Fintype (SimpleClass C)] :
    IsUnit (Matrix.of fun i j : SimpleClass C => normalizedS k ψ i.rep j.rep) ↔ r.IsModular k := by
  have m : (Matrix.of fun i j : SimpleClass C => normalizedS k ψ i.rep j.rep) =
      normalizedRibbonMatrix k r := by
    ext i j
    exact normalizedS_eq_normalizedRibbonMatrix k ψ r i j
  rw [m, normalizedRibbonMatrix_isUnit_iff k r]

end CatLib.BraidedFusionTrace
