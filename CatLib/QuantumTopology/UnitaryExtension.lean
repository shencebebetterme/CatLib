/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:11:20 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.MinimalExtension
public import CatLib.FusionCategory.Unitarity.PseudoUnitary
import CatLib.QuantumTopology.MinimalExtension
import CatLib.QuantumTopology.Ribbon
import CatLib.QuantumTopology.Unitary
import CatLib.FusionCategory.Witt.Positive
import CatLib.FusionCategory.ModularExtension.OddAmbient.Extension
import CatLib.FusionCategory.ModularExtension.OddAmbient.Scalars
import CatLib.FusionCategory.ModularExtension.OddAmbientOfCentre
import CatLib.FusionCategory.ModularExtension.Comparison
import CatLib.FusionCategory.Unitarity.Linear.Comparison
import CatLib.Models.GradedVec.Scalar.SVecBridge

/-! # Unitary minimal extensions

For a unitary slightly degenerate category, use its positive ribbon and the
odd component construction of quantum-topology R488. Convert the resulting
positive dagger into a complete C*-structure on the very same extension.
-/

public section
namespace CatLib
open CategoryTheory FusionCenter QuantumTopology
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe v u

/-- Every complex unitary slightly degenerate braided fusion category admits
a unitary minimal extension with the same object and morphism universes. -/
theorem SuperCenter.exists_unitaryMinimalExtension {C : Type u} [Category.{v} C]
    [BraidedFusionCategory ℂ C] [CStarCategory C] [UnitaryMonoidalCategory C]
    (s : SuperCenter ℂ C) :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : BraidedFusionCategory ℂ D)
      (_ : CStarCategory D) (_ : UnitaryMonoidalCategory D)
      (i : LinearBraidedEmbedding ℂ C D),
      IsMugerNondegenerate D ∧
      (∀ W, i.F.essImage W ↔ ∀ V, Centralizes (i.F.obj (s.F.obj V)) W) := by
  let := UnitaryFusionCategory.ofExisting C
  let := AdmitsFusion.ofExisting ℂ C
  let := isUnitaryBraided C
  obtain ⟨r,hr⟩ := pseudoUnitary_iff_positiveRibbon.mp (Unitary.pseudoUnitary C)
  have h : CatLib.TensorCategory.IsSuperModular C r.θ := by
    refine ⟨⟨AdmitsFusion.ofExisting ℂ C, isRibbon r⟩, ?_,
      ((slightlyDegenerate_iff (C := C)).mpr ⟨s⟩).trans CatLib.TensorCategory.VecG.isBraidedEquivalent_sVec⟩
    intro X hX
    obtain ⟨t,pos,e⟩ := ((positive_iff r).mpr hr).2 (CatLib.SimpleClass.of X)
    refine ⟨t,pos,?_⟩
    rw [RingHom.id_apply] at e
    rw [← e, CatLib.TensorCategory.ribbonScalarDim, CatLib.TensorCategory.ribbonScalarDim,
      CatLib.TensorCategory.ribbonDim, CatLib.TensorCategory.ribbonDim, QuantumTopology.trace, QuantumTopology.trace,
      TensorCategory.endScalar_eq_unitEndEquiv, TensorCategory.endScalar_eq_unitEndEquiv]
    obtain ⟨j⟩ := CatLib.SimpleClass.rep_iso X
    have z := r.trace_conjugate j (𝟙 _)
    rw [Category.id_comp, Iso.inv_hom_id] at z
    exact congrArg (TensorCategory.unitEndEquiv C ℂ).symm z
  let := CatLib.TensorCategory.toOtherRibbonCategory r.θ (isRibbon r)
  have hb := h.toOtherSuperModular
  have := hb.1
  obtain ⟨A⟩ := hb.nonempty_oddAmbient
  obtain ⟨K⟩ := A.nonempty_coefficients
  obtain ⟨M,⟨U⟩,_⟩ := A.exists_unitaryExtension K
  let := M.ribbon
  have := M.monoidalPreadditive
  have := M.monoidalLinear
  let := M.inclBraided
  have := M.inclAdditive
  have := M.inclLinear
  have := M.inclFull
  have := M.inclFaithful
  have := M.isModular
  let := CatLib.AdmitsFusion.ofExisting ℂ M.carrier
  obtain ⟨d,dl,m⟩ := CatLib.TensorCategory.UnitaryStructure.exists_isUnitaryModular U
  have hm : CatLib.TensorCategory.IsMinimalExtension M.incl := {
    isFusion := inferInstance
    hasTrivialMugerCenter := m.hasTrivialMugerCenter
    additive := inferInstance
    linear := inferInstance
    full := inferInstance
    faithful := inferInstance
    centralizer_map_mugerCenter := M.centralizer_eq }
  obtain ⟨c,u⟩ := QuantumTopology.exists_unitary M.carrier
  let := AdmitsFusion.withDuals ℂ M.carrier
  let := BraidedFusionCategory.ofExisting ℂ M.carrier
  have nd : IsMugerNondegenerate M.carrier := trivialMuger_iff.mp m.hasTrivialMugerCenter
  let i : LinearBraidedEmbedding ℂ C M.carrier :=
    { F := M.incl, ff := Functor.FullyFaithful.ofFullyFaithful M.incl }
  exact ⟨M.carrier,inferInstance,inferInstance,c,u,i,nd,(minimal_iff s i nd).mp hm⟩

end CatLib
