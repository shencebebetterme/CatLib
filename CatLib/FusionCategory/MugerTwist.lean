/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:06:01 +08:00
-/
module

public import CatLib.FusionCategory.MugerIntersection
public import CatLib.Modular.AlgebraicGaussSums

/-! # Detecting nondegenerate subcategories by twists -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
    (r : RibbonStructure C)
local notation "t" => twistScalar k r
local notation "u" => fusionUnitClass (C:=C) k

theorem transparent_twist_sq (i : SimpleClass C) (hi : S.mem i) (hc : S.centralizer.mem i) :
    t i ^ 2 = 1 := by
  let j := fusionDualClass k i
  have mul : (fusionMultiplicity k j.rep i.rep (u).rep : ℤ) = 1 :=
    (fusionMultiplicity_unit k j i).trans (ite_eq_left rfl)
  obtain ⟨f,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < fusionMultiplicity k j.rep i.rep (u).rep by omega)
  have c : Centralizes j.rep i.rep := (hc _ ((S.simple_rep j).mpr (S.dual i hi))).symm
  have nat := r.θ.hom.naturality f
  change f ≫ r.θ.hom.app (j.rep ⊗ i.rep) = r.θ.hom.app (u).rep ≫ f at nat
  rw [r.tensor,show (doubleBraiding j.rep i.rep).hom = 𝟙 _ from c,Category.id_comp,
    ← twistScalar_smul_id k r i,← twistScalar_smul_id k r j,← twistScalar_smul_id k r (u),
    twistScalar_vacuum_over,show t j = t i from ribbonTwist_dual_over k r i] at nat
  apply smul_left_injective k nz
  simpa [MonoidalCategory.tensorHom_def,Linear.comp_smul,Linear.smul_comp,smul_smul,sq] using nat

theorem nondegenerate_of_twist_sq
    (h : ∀ i, S.mem i → t i ^ 2 = 1 → i = u) : IsMugerNondegenerate S.Category := by
  rw [S.nondegenerate_iff_inf_centralizer]
  exact le_antisymm (fun i hi => h i hi.1 (S.transparent_twist_sq r i hi.1 hi.2)) (trivial_le _)

end CatLib.ClosedSimpleClasses
