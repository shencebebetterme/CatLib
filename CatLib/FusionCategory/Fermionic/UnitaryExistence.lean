/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:13:59 +08:00
-/
/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:11:20 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Two
public import CatLib.FusionCategory.Unitarity.PseudoUnitary
public import CatLib.FusionCategory.SuperWitt.MinimalExtension
import CatLib.FusionCategory.SuperWitt.Basic
import CatLib.Modular.PositiveTwist
import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge
import CatLib.FusionCategory.Unitarity.Braiding.Inverse
import CatLib.FusionCategory.Witt.Positive
import CatLib.FusionCategory.ModularExtension.OddAmbient.Extension
import CatLib.FusionCategory.ModularExtension.OddAmbient.Scalars
import CatLib.FusionCategory.ModularExtension.OddAmbientOfCentre
import CatLib.FusionCategory.ModularExtension.Comparison
import CatLib.FusionCategory.Unitarity.Linear.Comparison

/-! # The unitary sixteen-fold way over an arbitrary unitary base

The odd component construction of quantum-topology R488 gives the first
extension. Choosing operator norms keeps its dagger fixed. Rotating by
Ising then gives a unitary representative for every marked algebraic class.
-/

public section
namespace CatLib
open CategoryTheory FusionCenter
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
  let := TensorCategory.IsUnitaryBraidedFusion.ofExisting C
  obtain ⟨r,hr⟩ := pseudoUnitary_iff_positiveRibbon.mp (Unitary.pseudoUnitary C)
  have h : CatLib.TensorCategory.IsSuperModular C r.θ := by
    refine ⟨r.premodular ℂ, ?_,
      (slightlyDegenerate_iff (C := C) (k := ℂ)).mp ⟨s⟩⟩
    intro X hX
    exact ⟨fusionFPDim ℂ X, fusionFPDim_pos_of_nonzero ℂ X (Simple.not_isZero X),
      (ribbonScalarDim_eq_trace ℂ r X).trans (hr.dimension X)⟩
  let := r
  have hb := h.toUnitarySuperModular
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
  let := TensorCategory.IsUnitaryFusion.admitsCStarNorm M.carrier
  let c := AdmitsCStarNorm.toCStarCategory M.carrier
  let := AdmitsFusion.withDuals ℂ M.carrier
  let := BraidedFusionCategory.ofExisting ℂ M.carrier
  have nd : IsMugerNondegenerate M.carrier :=
    hasTrivialMugerCenter_iff_isMugerNondegenerate.mp m.hasTrivialMugerCenter
  let i : LinearBraidedEmbedding ℂ C M.carrier :=
    { F := M.incl, ff := Functor.FullyFaithful.ofFullyFaithful M.incl }
  exact ⟨M.carrier,inferInstance,inferInstance,c,m.toUnitaryMonoidalCategory,i,nd,
    (s.minimal_iff i).mp M.centralizer_eq⟩

end CatLib

namespace CatLib.Fermionic
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (B : SuperWitt.Model ℂ) [CStarCategory B.C] [UnitaryMonoidalCategory B.C]

/-- A unitary modular closure, including a unitary marked inclusion. -/
theorem exists_unitary_extension : ∃ X, UnitaryExtends B X := by
  obtain ⟨D,cat,fus,c,u,i,nd,t⟩ := B.base.exists_unitaryMinimalExtension
  let := UnitaryFusionCategory.ofExisting D
  exact ⟨⟨D,nd⟩,unitary_iff.mpr ⟨⟨i,(B.base.minimal_iff i).mpr t⟩,⟨c,u⟩⟩⟩

/-- The sixteen unitary modular closures exhaust *all* algebraic minimal
extensions up to braided equivalence preserving the positive twists. -/
theorem unitary_sixteen :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, UnitaryExtends B (U i)) ∧
      ∀ Y, Extends B Y → ∃! i, RibbonEquivalent Y (U i) := by
  obtain ⟨_,h⟩ := exists_unitary_extension B
  exact h.exhausts

/-- Every lift to the Witt group has a unitary representative over this base. -/
theorem unitary_iff_baseChange (x : WittGroup ℂ) :
    (∃ X, UnitaryExtends B X ∧ Witt.classOf X = x) ↔
      SuperWitt.baseChange ℂ x = SuperWitt.classOf B := by
  obtain ⟨X,h⟩ := exists_unitary_extension B
  rw [h.spectrum, ← (unitary_iff.mp h).1.baseChange, SuperWitt.baseChange_eq_iff]

theorem card_unitary :
    Nat.card {c : WittGroup ℂ // ∃ Y, UnitaryExtends B Y ∧ Witt.classOf Y = c} = 16 := by
  obtain ⟨_,h⟩ := exists_unitary_extension B
  exact h.card

variable {B} {X : Witt.Model ℂ}

/-- The equivalence to a unitary representative respects the specified
embedding, even if the original target has no chosen dagger. -/
theorem unitary_representative {i : LinearBraidedEmbedding ℂ B.C X.C}
    (hi : SuperWitt.IsMinimalExtension B X i) :
    ∃ (Y : Witt.Model ℂ) (j : LinearBraidedEmbedding ℂ B.C Y.C),
      UnitaryExtends B Y ∧ SuperWitt.IsMinimalExtension B Y j ∧ i.Over j := by
  obtain ⟨Y,y,e⟩ := (unitary_iff_baseChange B (Witt.classOf X)).mpr
    (show Extends B X from ⟨i,hi⟩).baseChange
  obtain ⟨j,hj⟩ := (unitary_iff.mp y).1
  exact ⟨Y,j,y,hj,(Extension.over_iff hi hj).mpr e.symm⟩

/-- Every algebraic extension of a unitary base admits a Hilbert space model. -/
theorem Extends.unitaryModel (x : Extends B X) :
    Nonempty (GradedHilbert.UnitaryModel X.C) := by
  obtain ⟨i,hi⟩ := x
  obtain ⟨Y,_,y,_,e,_⟩ := unitary_representative hi
  exact X.unitaryModel_iff_exists_wittModel.mpr ⟨Y,(unitary_iff.mp y).2,⟨e⟩⟩

/-- Positivity holds even for the original algebraic realization. -/
theorem Extends.pseudoUnitary (x : Extends B X) : IsPseudoUnitary X.C :=
  x.unitaryModel.some.pseudoUnitary

/-- Specialize the general existence theorem to a base of dimension two. -/
theorem unitary_two (d : fusionGlobalFPDim (C := B.C) ℂ = 2) :
    ∃ U, Sixteen (B := B) U := by
  obtain ⟨_,h⟩ := exists_unitary_extension B
  exact h.two d

end CatLib.Fermionic
