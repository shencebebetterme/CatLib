/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:49:31 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenterProjections
public import CatLib.FusionCategory.SimpleModuleGenerator
public import CatLib.TwoCategory.ChangeAlgebra
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition

/-! # Recovering the module category from a factor of the full center -/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction ModuleInternalHom FusionCenter
open scoped MonoidalLeftAction MonObj Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A : C} [MonObj A] (P : FullCenter A)

variable [Nonempty (SimpleClass (RightModules A))]
    (ss : ∀ m : RightModules A, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A))


include ss irr in
/-- Any connected algebra factor of the underlying full center is an
internal end at a simple module. -/
theorem exists_component {D : Mon C} (g : P.underlyingAlgebra ⟶ D) (t : AlgebraBlock g)
    (d : Module.finrank ℂ (𝟙_ C ⟶ D.X) = 1)
    [Fintype (SimpleClass (RightModules A))]
    {H : SimpleClass (RightModules A) → C}
    (r : ∀ i : SimpleClass (RightModules A), ModuleInternalHom C i.rep i.rep (H i)) :
    ∃ i, Nonempty (endAlgebra (r i) ≅ D) := by
  let := RightModules.linearModuleCategory ℂ A
  have nz : g.hom ≠ 0 := by
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℂ (𝟙_ C ⟶ D.X) by rw [d]; exact one_pos)
    intro z
    exact hf (by rw [← Category.comp_id f,← t.section_π,z,comp_zero,comp_zero])
  have ex : ∃ i, P.inclusion r ss irr i ≫ g.hom ≠ 0 := by
    by_contra! q
    apply nz
    erw [← Category.id_comp g.hom,← P.sum_projections r ss irr,Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc,q i,comp_zero]
  obtain ⟨i,w⟩ := ex
  exact ⟨i,AlgebraBlock.iso_of_overlap ℂ (P.block r ss irr i) t
    (CanonicalAlgebra.connected_internalEnd ℂ (r i)) d w⟩

include ss irr in
theorem reconstruct {D : Mon C} (g : P.underlyingAlgebra ⟶ D) (t : AlgebraBlock g)
    (d : Module.finrank ℂ (𝟙_ C ⟶ D.X) = 1) :
    Nonempty (ModuleEquivalence C (RightModules A) (RightModules D.X)) := by
  let := RightModules.finiteAbelian ℂ (Mon.mk A)
  let := RightModules.linearModuleCategory ℂ A
  let := SimpleClass.fintype ℂ (RightModules A)
  let h (m n : RightModules A) := fusionWitness (C := C) ℂ m n
  obtain ⟨i,⟨e⟩⟩ := P.exists_component ss irr g t d (fun i => h i.rep i.rep)
  exact ⟨(reconstructionFromSimple ss irr i (h i.rep)).trans (TwoCategory.rightModulesEquivalence e)⟩

variable {B : C} [MonObj B] (Q : FullCenter B) [Nonempty (SimpleClass (RightModules B))]
    (tt : ∀ m : RightModules B, IsFiniteSemisimple m)
    (jrr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules B))
include ss irr tt jrr in
/-- Forgetting the central structure still leaves enough information to
recover the module category up to module equivalence. -/
theorem moduleEquivalence_of_underlyingIso (a : P.underlyingAlgebra ≅ Q.underlyingAlgebra) :
    Nonempty (ModuleEquivalence C (RightModules A) (RightModules B)) := by
  let := RightModules.finiteAbelian ℂ (Mon.mk B)
  let := RightModules.linearModuleCategory ℂ B
  let := SimpleClass.fintype ℂ (RightModules B)
  let h (m n : RightModules B) := fusionWitness (C := C) ℂ m n
  let i : SimpleClass (RightModules B) := Classical.choice inferInstance
  let s := Q.block (fun j => h j.rep j.rep) tt jrr i
  obtain ⟨F⟩ := P.reconstruct ss irr _ (s.transport a)
    (CanonicalAlgebra.connected_internalEnd ℂ (h i.rep i.rep))
  exact ⟨F.trans (reconstructionFromSimple tt jrr i (h i.rep)).inverse⟩

end CatLib.FullCenter
