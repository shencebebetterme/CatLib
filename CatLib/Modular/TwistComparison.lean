/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:18:33 +08:00
-/
module

public import CatLib.Modular.TwistTransport
public import CatLib.TensorCategory.Ribbon.EquivalenceTransport
import CatLib.CategoryTheory.Semisimple.FiniteNaturalMaps

/-! # Testing a ribbon comparison on simple objects

For a fixed braided equivalence, preservation of the whole twist is
equivalent to matching its eigenvalues at the induced simple labels.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]

theorem RibbonStructure.eq_of_twistScalar {r s : RibbonStructure C}
    (h : ∀ i, twistScalar k r i = twistScalar k s i) : r = s := by
  apply RibbonStructure.ext_twist
  apply Iso.ext
  apply Semisimple.additive_natTrans_ext (IsMultifusionCategory.semisimple (k:=k)) (𝟭 C) (𝟭 C)
  intro i
  rw [← twistScalar_smul_id k r,← twistScalar_smul_id k s,h]

theorem LinearBraidedEquivalence.preservesTwist_iff_scalars
    {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
    (E : LinearBraidedEquivalence k C D) (r : RibbonStructure C) (s : RibbonStructure D) :
    TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ ↔
      ∀ i, twistScalar k r i = twistScalar k s (SimpleClass.equivOfEquivalence E.equiv i) := by
  refine ⟨fun h i => (twistScalar_map_equivalence r s E.equiv h i).symm,fun h => ?_⟩
  apply (RibbonStructure.pullback_eq_iff E.equiv.functor r s).mp
  apply RibbonStructure.eq_of_twistScalar (k := k)
  intro i
  exact (twistScalar_map_equivalence _ s E.equiv (s.map_pullback E.equiv.functor) i).symm.trans
    (h i).symm

end CatLib
