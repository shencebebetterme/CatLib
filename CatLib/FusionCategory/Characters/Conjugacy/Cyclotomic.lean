/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:44:15 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.Orthogonality
public import CatLib.FusionCategory.Sphericalization.CyclotomicTransfer

/-! # Cyclotomic integrality of the character table -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.CharacterTable
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] {C : Type 1} [Category.{0} C]
    [FusionCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    (p : PivotalStructure C)
local notation "R" => k ⊗[ℤ] GrothendieckRing C
local notation "B" => (GrothendieckRing.compositionBasis (C := C) k).baseChange k
local notation "U" => I.obj (𝟙_ C)
variable [Fintype (SimpleClass C)]
local notation "A" => Sigma.fst (U)
local notation "D" => fusionDualClass (C := C) k
local notation "G" => categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)
variable (n : categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) ≠ 0)
variable (r : Conjugacy k I)
local notation "o" => fusionUnitClass (C := C) k
variable [IsMulCommutative (k ⊗[ℤ] GrothendieckRing C)]

/-- Shimizu 6.12. A single root suffices for every entry of a fixed column. -/
theorem cyclotomic :
    ∃ m : ℕ, ∃ z : k, 0 < m ∧ IsPrimitiveRoot z m ∧
      ∀ i, entry k a p n r i ∈ Algebra.adjoin ℤ ({z} : Set k) := by
  let χ : GrothendieckRing C →+* k :=
    (evaluation k a p n r).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  obtain ⟨m,z,h,t,w⟩ := FusionCategory.character_values_cyclotomic k χ
  refine ⟨m,z,h,t,fun i => ?_⟩
  rw [← evaluate_basis,Module.Basis.baseChange_apply,GrothendieckRing.compositionBasis_apply]
  exact w (GrothendieckRing.of i.rep)

end CatLib.FusionCenter.CharacterTable
