/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SimpleDimension

public import CatLib.TensorCategory.Sphericalization.SphericalChannels
public import CatLib.TensorCategory.Pivotal.PivotalTensor

/-! # Computing the quantum dimension from the signed fusion channels

Compare a normalized lift to the natural extension of the lifts of the
simples. Their ratio acts by an involution. Its fixed subobject represents
precisely the positive channels. The trace of the involution counts that
subobject twice and subtracts the trace of the whole object.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib
open CatLib.FusionCenter (quantumDimension quantumDimension_natural_sum)

namespace CatLib

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

omit [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] in
private theorem fixed_equiv {X Y : C} (u : Y ⟶ Y) (T : Module.End ℂ (X ⟶ Y))
    (hT : ∀ f, T f = f ≫ u) :
    Module.finrank ℂ (X ⟶ kernel (u - 𝟙 Y)) = Module.finrank ℂ (T.eigenspace 1) := by
  let k := kernel.ι (u - 𝟙 Y)
  have fixed : k ≫ u = k := by
    have h := kernel.condition (u - 𝟙 Y)
    simpa [Preadditive.comp_sub, sub_eq_zero, k] using h
  let e : (X ⟶ kernel (u - 𝟙 Y)) ≃ₗ[ℂ] T.eigenspace 1 := {
    toFun := fun a => ⟨a ≫ k, by
      rw [Module.End.mem_eigenspace_iff, hT, Category.assoc, fixed, one_smul]⟩
    invFun := fun a => kernel.lift _ a.1 (by
      rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero, ← hT]
      simpa using Module.End.mem_eigenspace_iff.mp a.2)
    left_inv := fun a => (cancel_mono k).mp (kernel.lift_ι _ _ _)
    right_inv := fun a => Subtype.ext (kernel.lift_ι _ _ _)
    map_add' := fun a b => Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
    map_smul' := fun z a => Subtype.ext (Linear.smul_comp _ _ _ z a k) }
  exact e.finrank_eq

/-- For an arbitrary normalized lift, a simple's contribution to the quantum
dimension is its signed channel multiplicity times the dimension of its lift. -/
theorem quantumDimension_eq_signed_sum [Fintype (SimpleClass C)]
    {δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C} (s : ∀ i : SimpleClass C, NormalizedLift i.rep (δ.app i.rep))
    {Y : C} (t : NormalizedLift Y (δ.app Y)) :
    quantumDimension ℂ t.1.hom = ∑ i : SimpleClass C,
      ((Module.finrank ℂ ((channelOperator (s i) t).eigenspace 1) : ℂ) -
        Module.finrank ℂ ((channelOperator (s i) t).eigenspace (-1))) * quantumDimension ℂ (s i).1.hom := by
  obtain ⟨p, hp, _⟩ := exists_natIso_doubleDual_of_lifts δ s
  let u : Y ⟶ Y := p.hom.app Y ≫ t.1.inv
  have channel (i : SimpleClass C) (f : i.rep ⟶ Y) : channelOperator (s i) t f = f ≫ u := by
    change (s i).1.hom ≫ (doubleDual C).map f ≫ t.1.inv = _
    rw [← hp, ← Category.assoc, ← p.hom.naturality f, Category.assoc]
    rfl
  have invol : u ≫ u = 𝟙 Y := by
    apply hom_ext_from_simple ℂ
    intro i f
    rw [← Category.assoc, ← channel i, ← channel i, channelOperator_involutive, Category.comp_id]
  have ut : u ≫ t.1.hom = p.hom.app Y := by simp [u]
  have tu : t.1.hom = u ≫ p.hom.app Y := by rw [← ut, ← Category.assoc, invol, Category.id_comp]
  let j := kernel.ι (u - 𝟙 Y)
  have fixed : j ≫ u = j := by
    simpa [j, Preadditive.comp_sub, sub_eq_zero] using kernel.condition (u - 𝟙 Y)
  let proj : Y ⟶ kernel (u - 𝟙 Y) := kernel.lift _ ((2 : ℂ)⁻¹ • (𝟙 Y + u)) (by
    simp [Linear.smul_comp, Preadditive.comp_sub, Preadditive.add_comp, invol, add_comm])
  have pr : proj ≫ j = (2 : ℂ)⁻¹ • (𝟙 Y + u) := kernel.lift_ι _ _ _
  have spl : j ≫ proj = 𝟙 _ := by
    apply (cancel_mono j).mp
    rw [Category.assoc, pr, Linear.comp_smul, Preadditive.comp_add, Category.comp_id, fixed, Category.id_comp]
    module
  have decomp : t.1.hom = (2 : ℂ) • ((proj ≫ j) ≫ p.hom.app Y) -
      (show Y ⟶ (doubleDual C).obj Y from p.hom.app Y) := by
    rw [tu, pr, Linear.smul_comp, Preadditive.add_comp, Category.id_comp]
    module
  have retract : quantumDimension ℂ ((proj ≫ j) ≫ p.hom.app Y) =
      quantumDimension ℂ (p.hom.app (kernel (u - 𝟙 Y))) := by
    unfold quantumDimension
    apply congrArg
    rw [Category.assoc, FusionCenter.leftQuantumTrace_cyclic, Category.assoc, ← p.hom.naturality proj,
      Functor.id_map, ← Category.assoc, spl, Category.id_comp]
  change FusionCenter.quantumDimensionLinear ℂ Y t.1.hom = _
  rw [decomp, map_sub, map_smul]
  change 2 * quantumDimension ℂ ((proj ≫ j) ≫ p.hom.app Y) - quantumDimension ℂ (p.hom.app Y) = _
  rw [retract, quantumDimension_natural_sum ℂ p _, quantumDimension_natural_sum ℂ p Y,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fixed_equiv u (channelOperator (s i) t) (channel i), hp i]
  have hin := signed_multiplicities_add (s i) t
  have hc := congrArg ((↑) : ℕ → ℂ) hin
  push_cast at hc
  linear_combination (quantumDimension ℂ (s i).1.hom) * hc

end CatLib
