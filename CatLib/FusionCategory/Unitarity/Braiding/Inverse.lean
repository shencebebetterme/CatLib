/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:02:51 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Linear
public import CatLib.FusionCategory.Unitarity.Braiding.Contraction
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-! # Comparing a crossing with the adjoint of its inverse -/
@[expose] public section
noncomputable section
open CategoryTheory Category MonoidalCategory
namespace CatLib.Unitary
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]
namespace Crossing
variable {V X Y : C} (c : HalfBraiding V)

theorem inverse_tensor (X Y : C) :
    (c.β (X ⊗ Y)).inv = (α_ X Y V).hom ≫ X ◁ (c.β Y).inv ≫ (α_ X V Y).inv ≫
      (c.β X).inv ▷ Y ≫ (α_ V X Y).hom := by
  have p : c.β (X ⊗ Y) = (α_ _ _ _).symm ≪≫ whiskerRightIso (c.β X) Y ≪≫
      (α_ _ _ _) ≪≫ whiskerLeftIso X (c.β Y) ≪≫ (α_ _ _ _).symm :=
    Iso.ext (c.monoidal X Y)
  rw [p]
  simp only [Iso.trans_inv,whiskerLeftIso_inv,whiskerRightIso_inv,Iso.symm_inv,Category.assoc]

def dual : HalfBraiding V where
  β X := DaggerCategory.daggerIso (c.β X).symm
  monoidal X Y := by
    change dagger (c.β (X ⊗ Y)).inv = _
    rw [inverse_tensor]
    simp only [DaggerCategory.dagger_comp,dagger_whiskerRight,dagger_whiskerLeft,
      show dagger (α_ V X Y).hom = _ from associator_unitary _ _ _,
      show dagger (α_ X V Y).inv = (α_ X V Y).hom from (associator_unitary _ _ _).symm,
      show dagger (α_ X Y V).hom = _ from associator_unitary _ _ _,Category.assoc]
    rfl
  naturality {X Y} f := by
    have t : (c.β Y).inv ≫ V ◁ dagger f = dagger f ▷ V ≫ (c.β X).inv := by
      apply (cancel_epi (c.β Y).hom).mp
      rw [Iso.hom_inv_id_assoc,← Category.assoc,← c.naturality,Category.assoc,
        Iso.hom_inv_id,comp_id]
    simpa [DaggerCategory.daggerIso] using congrArg dagger t

theorem agree [Simple V] {Z : C} {f g : V ⟶ Z} {a b d : ℝ}
    (p : a ≤ d) (q : b ≤ d) (F : f ≫ dagger f = (a : ℂ) • 𝟙 _)
    (G : g ≫ dagger g = (b : ℂ) • 𝟙 _) (H : f ≫ dagger g = (d : ℂ) • 𝟙 _) :
    f = g := by
  have K := congrArg dagger H
  simp only [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,dagger_smul,
    DaggerCategory.dagger_id,Complex.star_def,Complex.conj_ofReal] at K
  have L : dagger (f - g) = dagger f - dagger g := by
    apply add_right_cancel (b := dagger g)
    rw [← dagger_add,sub_add_cancel,sub_add_cancel]
  obtain ⟨r,h,t⟩ := simple_square (f - g)
  rw [L,Preadditive.sub_comp,Preadditive.comp_sub,Preadditive.comp_sub,F,G,H,K,
    ← sub_smul,← sub_smul,← sub_smul] at t
  have k : a - d - (d - b) = r := by exact_mod_cast smul_left_injective ℂ (id_nonzero V) t
  apply sub_eq_zero.mp
  apply (comp_dagger_eq_zero_iff _).mp
  rw [L,Preadditive.sub_comp,Preadditive.comp_sub,Preadditive.comp_sub,F,G,H,K,
    ← sub_smul,← sub_smul,← sub_smul,t,show r = 0 by linarith]
  simp

theorem simple_unitary [Simple V] (Y : C) : IsUnitaryIso (c.β Y) := by
  let u := η_ Y (Yᘁ : C)
  let := RingCategory.simpleUnit (C := C) ℂ
  obtain ⟨d,h,t⟩ := simple_square u
  obtain ⟨a,p,H⟩ := contraction c u h t
  obtain ⟨b,q,K⟩ := contraction (dual c) u h t
  have e : (c.β Y).hom = dagger (c.β Y).inv := by
    apply (tensorRightHomEquiv V Y (Yᘁ : C) (Y ⊗ V)).injective
    have z : bend u (c.β Y).hom = bend u (dagger (c.β Y).inv) := agree p q H K (mixed u t (c.β Y))
    simpa only [tensorRightHomEquiv,Equiv.coe_fn_mk,bend,start,u,Category.assoc] using z
  exact (congrArg dagger e).trans (DaggerCategory.dagger_dagger _)

end Crossing

/-- Galindo, Theorem 3.2. -/
theorem automatic_braiding [BraidedCategory C] (X Y : C) : IsUnitaryIso (β_ X Y) := by
  apply Semisimple.map_ext_simple (tensorLeft Y)
    (IsMultifusionCategory.semisimple (k := ℂ) X)
  intro i f
  change Y ◁ f ≫ dagger (β_ X Y).hom = Y ◁ f ≫ (β_ X Y).inv
  have h : dagger (β_ i.rep Y).hom = (β_ i.rep Y).inv :=
    Crossing.simple_unitary (V := i.rep) (Center.ofBraidedObj i.rep).2 Y
  have t := congrArg dagger (BraidedCategory.braiding_naturality_left (dagger f) Y)
  simp only [DaggerCategory.dagger_comp,dagger_whiskerRight,dagger_whiskerLeft,
    DaggerCategory.dagger_dagger,h] at t
  rw [← t,BraidedCategory.braiding_inv_naturality_right]

/-- A braiding on a unitary fusion category is automatically compatible
with its given dagger. -/
theorem _root_.CatLib.TensorCategory.IsUnitaryBraidedFusion.ofExisting
    (C : Type*) [Category* C] [UnitaryFusionCategory C] [BraidedCategory C]
    [AdmitsFusion ℂ C] : CatLib.TensorCategory.IsUnitaryBraidedFusion C where
  toIsUnitaryFusion := CatLib.TensorCategory.IsUnitaryFusion.ofExisting C
  dagger_braiding := automatic_braiding

end CatLib.Unitary
