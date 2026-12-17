/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:20:50 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.TwistInvolution

/-! # Fixed algebras of involutions

Restricting the separability section to the even subalgebra, then
projecting on each factor, divides its normalization by two.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Algebra
variable {C : Type*} [Category* C] [MonoidalCategory C] {A B : C} [MonObj A]

private theorem liftMon [BraidedCategory C] [IsCommMonObj A] (i : B ⟶ A) [Mono i]
    (e : 𝟙_ C ⟶ B) (m : B ⊗ B ⟶ B) (he : e ≫ i = η[A]) (hm : m ≫ i = (i ⊗ₘ i) ≫ μ[A]) :
    ∃ (_ : MonObj B), IsCommMonObj B ∧ IsMonHom i := by
  let b : MonObj B := {
    one := e
    mul := m
    one_mul := by
      apply (cancel_mono i).mp
      rw [Category.assoc, hm, whiskerRight_comp_tensorHom_assoc, he, tensorHom_def',
        Category.assoc, MonObj.one_mul, leftUnitor_naturality]
    mul_one := by
      apply (cancel_mono i).mp
      rw [Category.assoc, hm, whiskerLeft_comp_tensorHom_assoc, he, MonoidalCategory.tensorHom_def,
        Category.assoc, MonObj.mul_one, rightUnitor_naturality]
    mul_assoc := by
      apply (cancel_mono i).mp
      rw [Category.assoc, Category.assoc, Category.assoc, hm, whiskerRight_comp_tensorHom_assoc,
        whiskerLeft_comp_tensorHom_assoc, hm, ← tensorHom_comp_whiskerRight_assoc,
        MonObj.mul_assoc, associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc] }
  refine ⟨b, ⟨?_⟩, he, hm⟩
  apply (cancel_mono i).mp
  change ((β_ B B).hom ≫ m) ≫ i = m ≫ i
  rw [Category.assoc, hm, ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]

variable [MonObj B] (i : B ⟶ A) [IsMonHom i] (q : A ⟶ B)

/-- Restrict a bimodule comultiplication along an algebra inclusion
equipped with a bimodule projection. -/
theorem restrict_comul (l : i ▷ A ≫ μ[A] ≫ q = B ◁ q ≫ μ[B])
    (r : A ◁ i ≫ μ[A] ≫ q = q ▷ B ≫ μ[B])
    {s : A ⟶ A ⊗ A} (hs : IsBimoduleComultiplication s) :
    IsBimoduleComultiplication (i ≫ s ≫ (q ⊗ₘ q)) := by
  constructor
  · rw [← Category.assoc, IsMonHom.mul_hom, Category.assoc, ← Category.assoc μ[A],
      hs.1, Category.assoc, Category.assoc, tensorHom_comp_whiskerLeft_assoc,
      ← whiskerLeft_comp_tensorHom_assoc i, whiskerLeft_comp, whiskerLeft_comp,
      Category.assoc, Category.assoc]
    rw [tensorHom_def' i s, Category.assoc, ← tensorHom_id i, ← id_tensorHom_id,
      ← id_tensorHom B (q ⊗ₘ q), associator_inv_naturality_assoc,
      associator_inv_naturality_assoc, tensorHom_id, id_tensorHom,
      whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight,
      whiskerRight_comp_tensorHom, tensorHom_id, l]
  · rw [← Category.assoc, IsMonHom.mul_hom, Category.assoc, ← Category.assoc μ[A],
      hs.2, Category.assoc, Category.assoc, tensorHom_comp_whiskerRight_assoc,
      ← whiskerRight_comp_tensorHom_assoc i, comp_whiskerRight, comp_whiskerRight,
      Category.assoc, Category.assoc]
    rw [MonoidalCategory.tensorHom_def s i, Category.assoc, ← id_tensorHom _ i, ← id_tensorHom_id,
      ← tensorHom_id (q ⊗ₘ q), associator_naturality_assoc,
      associator_naturality_assoc, id_tensorHom, tensorHom_id,
      whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft,
      whiskerLeft_comp_tensorHom, id_tensorHom, r]

end Algebra

section Projection
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A B : C}
    [MonObj A] [MonObj B] {i : B ⟶ A} [IsMonHom i] {q : A ⟶ B}
    {a : A ⟶ A} (ha : μ[A] ≫ a = (a ⊗ₘ a) ≫ μ[A]) (hi : i ≫ q = 𝟙 B)
    (hq : q ≫ i = average a) (fix : i ≫ a = i)
include ha hi hq fix

theorem average_right : A ◁ i ≫ μ[A] ≫ q = q ▷ B ≫ μ[B] := by
  let : IsSplitMono i := IsSplitMono.mk' ⟨q,hi⟩
  apply (cancel_mono i).mp
  rw [Category.assoc, Category.assoc, hq, Category.assoc, IsMonHom.mul_hom i,
    whiskerRight_comp_tensorHom_assoc, hq, average, Linear.comp_smul, Linear.comp_smul,
    Preadditive.comp_add, Category.comp_id, ha, Preadditive.comp_add,
    whiskerLeft_comp_tensorHom_assoc, fix]
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalPreadditive.add_whiskerRight, id_whiskerRight, Category.assoc,
    Linear.smul_comp, Preadditive.add_comp, Category.id_comp]

theorem average_left : i ▷ A ≫ μ[A] ≫ q = B ◁ q ≫ μ[B] := by
  let : IsSplitMono i := IsSplitMono.mk' ⟨q,hi⟩
  apply (cancel_mono i).mp
  rw [Category.assoc, Category.assoc, hq, Category.assoc, IsMonHom.mul_hom i,
    whiskerLeft_comp_tensorHom_assoc, hq, average, Linear.comp_smul, Linear.comp_smul,
    Preadditive.comp_add, Category.comp_id, ha, Preadditive.comp_add,
    whiskerRight_comp_tensorHom_assoc, fix]
  simp only [tensorHom_def', MonoidalLinear.whiskerLeft_smul,
    MonoidalPreadditive.whiskerLeft_add, whiskerLeft_id, Category.assoc,
    Linear.smul_comp, Preadditive.add_comp, Category.id_comp]

theorem average_section [BraidedCategory C] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (sq : a ≫ a = 𝟙 A) (hne : a ≠ 𝟙 A) : IsSeparableAlgebraObject B := by
  obtain ⟨s, hs, split⟩ := h.1.2
  have z := h.twistedProduct_zero hs a ha hne
  have z' : s ≫ A ◁ a ≫ μ[A] = 0 := by
    have eq := congrArg (· ≫ a) z
    rw [zero_comp, Category.assoc, Category.assoc, ha, whiskerRight_comp_tensorHom_assoc,
      sq, id_tensorHom] at eq
    exact eq
  refine ⟨(2 : ℂ) • (i ≫ s ≫ (q ⊗ₘ q)), Frobenius.FiberPairing.bimodule_smul ℂ _
    (restrict_comul i q (average_left ha hi hq fix) (average_right ha hi hq fix) hs), ?_⟩
  let : IsSplitMono i := IsSplitMono.mk' ⟨q,hi⟩
  apply (cancel_mono i).mp
  have avg : s ≫ (average a ⊗ₘ average a) ≫ μ[A] = (2 : ℂ)⁻¹ • average a := by
    have eq : s ≫ a ▷ A ≫ A ◁ a ≫ μ[A] = a := by
      rw [← MonoidalCategory.tensorHom_def_assoc, ← ha, ← Category.assoc, split, Category.id_comp]
    simp only [average, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, Category.assoc, Preadditive.add_comp,
      Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, id_whiskerRight,
      whiskerLeft_id, Category.id_comp, z, z', eq, split, zero_add, add_zero, smul_add, smul_zero]
  rw [Category.assoc, IsMonHom.mul_hom, Linear.smul_comp, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom_assoc, hq, avg, Linear.comp_smul, average_fixes fix,
    smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0), Category.id_comp]

end Projection

section Fixed
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C)

include h in
/-- The fixed algebra of a nontrivial twist is again connected étale. -/
theorem exists_fixed (hne : r.θ.hom.app A ≠ 𝟙 A) :
    ∃ (B : C) (_ : MonObj B) (i : B ⟶ A) (_ : IsMonHom i),
      IsConnectedEtaleAlgebraObject ℂ B ∧ r.θ.hom.app B = 𝟙 B ∧
      ∃ q : A ⟶ B, i ≫ q = 𝟙 B ∧ q ≫ i = average (r.θ.hom.app A) ∧
        i ≫ r.θ.hom.app A = i ∧ A ◁ i ≫ μ[A] ≫ q = q ▷ B ≫ μ[B] := by
  let := h.1.1
  let a : A ⟶ A := r.θ.hom.app A
  have sq : a ≫ a = 𝟙 A := h.twist_square r
  have ha : μ[A] ≫ a = (a ⊗ₘ a) ≫ μ[A] := r.toBraidingTwist.mul_hom A
  obtain ⟨B,i,q,hi,hq,fix⟩ := split_average sq
  let : IsSplitMono i := IsSplitMono.mk' ⟨q,hi⟩
  have e (f : 𝟙_ C ⟶ A) : (f ≫ q) ≫ i = f := by
    have n : f ≫ a = r.θ.hom.app (𝟙_ C) ≫ f := r.θ.hom.naturality f
    erw [show r.θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) from FusionCenter.twist_tensorUnit _,
      Category.id_comp] at n
    rw [Category.assoc, hq, average_fixes n]
  have m : ((i ⊗ₘ i) ≫ μ[A] ≫ q) ≫ i = (i ⊗ₘ i) ≫ μ[A] := by
    rw [Category.assoc, Category.assoc, hq, ← Category.assoc]
    apply average_fixes
    rw [Category.assoc, ha, tensorHom_comp_tensorHom_assoc, fix]
  obtain ⟨b,comm,im⟩ := liftMon i _ _ (e η[A]) m
  have d : (𝟙_ C ⟶ B) ≃ₗ[ℂ] (𝟙_ C ⟶ A) := {
    toFun f := f ≫ i
    invFun f := f ≫ q
    left_inv f := by change (f ≫ i) ≫ q = f; rw [Category.assoc,hi,Category.comp_id]
    right_inv := e
    map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _
    map_smul' _ _ := Linear.smul_comp _ _ _ _ _ _ }
  refine ⟨B,b,i,im,⟨⟨comm, average_section ha hi hq fix h sq hne⟩, d.finrank_eq.trans h.2⟩,
    ?_,q,hi,hq,fix,average_right ha hi hq fix⟩
  apply (cancel_mono i).mp
  exact (r.θ.hom.naturality i).symm.trans (fix.trans (Category.id_comp _).symm)

end Fixed
end CatLib.ModularHeight
