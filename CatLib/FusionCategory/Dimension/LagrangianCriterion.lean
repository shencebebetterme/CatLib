/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:13:29 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicCondensation
public import CatLib.FusionCategory.LagrangianModules
public import CatLib.FusionCategory.Pointed.RankOne
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.GlobalDim.Choice

/-! # Detecting a Lagrangian algebra by its local modules

The intrinsic dimension test and the decomposition of every local module
into copies of the regular module both characterize braided equivalence
with finite-dimensional vector spaces. See Kirillov–Ostrik (2002) and
Davydov–Müger–Nikshych–Ostrik (2013). -/

public section
namespace CatLib
open CategoryTheory MonoidalCategory Limits TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe v u

/-- A finite sum of units may be presented by any bilimit bicone. -/
theorem isSumOfTensorUnits_iff_bicone {D : Type*} [Category* D] [MonoidalCategory D]
    [HasZeroMorphisms D] [HasFiniteBiproducts D] (M : D) :
    IsSumOfTensorUnits M ↔ ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ D),
      Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt) := by
  constructor
  · rintro ⟨n, e⟩
    exact ⟨n, biproduct.bicone _, ⟨biproduct.isBilimit _⟩, e⟩
  · rintro ⟨n, b, ⟨hb⟩, ⟨e⟩⟩
    exact ⟨n, ⟨e ≪≫ biproduct.uniqueUpToIso _ hb⟩⟩

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)

include nd

include h in
/-- Numerical rank of the local category detects a Lagrangian algebra. -/
theorem isLagrangianAlgebra_iff_local_rank_one :
    IsLagrangianAlgebra k A ↔ Nat.card (SimpleClass (LocalModules A)) = 1 := by
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  exact (isLagrangianAlgebra_iff_local_dimension_one k A h nd).trans
    (fusionGlobalFPDim_eq_one_iff_rank_one k)

/-- The equivalence to vector spaces is a faithful exact linear braided
functor, with no equality of hom and field universes required. -/
theorem isLagrangianAlgebra_iff_local_isBraidedEquivalent :
    letI := LocalModules.braidedFusion k A h
    IsLagrangianAlgebra k A ↔ IsBraidedEquivalent k (LocalModules A) (FGModuleCat.{v} k) := by
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  exact (isLagrangianAlgebra_iff_local_rank_one k A h nd).trans
    (braided_equivalent_vec_iff_rank_one k).symm

namespace LocalModules

/-- The dimension criterion works for any right duals on the category
of right modules, independently of the ones induced by separability. -/
theorem intrinsicIndex_iff_vec :
    letI := h.1.1
    letI := braidedFusion k A h
    ∀ [RightRigidCategory (RightModules A)],
      (globalDim k C / globalDim k (RightModules A)) ^ 2 = globalDim k C ↔
        IsBraidedEquivalent k (LocalModules A) (FGModuleCat.{v} k) := by
  let := h.1.1
  let := braidedFusion k A h
  intro R
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := AdmitsFusion.ofExisting k (RightModules A)
  rw [globalDim_eq_of_rightRigid k (RightModules A) R
    (RightModules.rigid k A h.1.2).toRightRigidCategory]
  exact (isLagrangianAlgebra_iff_intrinsicIndex k A h nd).symm.trans
    (isLagrangianAlgebra_iff_local_isBraidedEquivalent k A h nd)

/-- The regular module generates the local category by finite direct sums
precisely when the local category is braided equivalent to vector spaces. -/
theorem vec_iff_unit_bicones :
    letI := braidedFusion k A h
    IsBraidedEquivalent k (LocalModules A) (FGModuleCat.{v} k) ↔
      ∀ M : LocalModules A, ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ (LocalModules A)),
        Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt) := by
  let := braidedFusion k A h
  refine (isLagrangianAlgebra_iff_local_isBraidedEquivalent k A h nd).symm.trans ?_
  exact (isLagrangianAlgebra_iff_local_units k A h nd).trans
    (forall_congr' isSumOfTensorUnits_iff_bicone)

/-- A simple local module outside the unit class witnesses failure of
the equivalence to vector spaces. -/
theorem not_vec_iff_exists_nonunit :
    letI := braidedFusion k A h
    ¬ IsBraidedEquivalent k (LocalModules A) (FGModuleCat.{v} k) ↔
      ∃ i : SimpleClass (LocalModules A), i ≠ fusionUnitClass k := by
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  rw [← isLagrangianAlgebra_iff_local_isBraidedEquivalent k A h nd,
    isLagrangianAlgebra_iff_local_dimension_one k A h nd,
    fusionGlobalFPDim_eq_one_iff_unitClass, not_forall]

end LocalModules
end CatLib
