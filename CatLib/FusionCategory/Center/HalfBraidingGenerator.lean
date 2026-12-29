/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:31:17 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.TensorCategory.Center.Averaging.InductionCoend.Properties
public import CatLib.TensorCategory.FusionSubcategory
public import CatLib.TensorCategory.Basic

/-! # Detecting central lifts on simple generators

If a test object occurs in its own tensor square and its product with a
central object is simple, Schur's lemma and the hexagon force the crossing
on this test object. The equality propagates to products and retracts.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] {A X Y : C}
    {b d : HalfBraiding A}

theorem crossing_eq_tensor (u : (b.β X).hom = (d.β X).hom)
    (v : (b.β Y).hom = (d.β Y).hom) : (b.β (X ⊗ Y)).hom = (d.β (X ⊗ Y)).hom := by
  rw [b.monoidal,d.monoidal,u,v]

theorem crossing_eq_retract (r : Retract X Y) (v : (b.β Y).hom = (d.β Y).hom) :
    (b.β X).hom = (d.β X).hom := by
  have w := b.naturality_assoc r.i (r.r ▷ A)
  rw [v,d.naturality_assoc,← comp_whiskerRight,r.retract,id_whiskerRight,
    Category.comp_id,Category.comp_id] at w
  exact w.symm

end

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {A X : C}

theorem crossing_eq_of_simple [IsAlgClosed k] [Simple (A ⊗ X)]
    (b d : HalfBraiding A) (r : Retract X (X ⊗ X)) :
    (b.β X).hom = (d.β X).hom := by
  have := AdmitsLocallyFinite.ofExisting (C := C) k
  obtain ⟨z,h⟩ := AdmitsLocallyFinite.exists_eq_smul_id_of_simple k (A ⊗ X)
    inferInstance ((b.β X).hom ≫ (d.β X).inv)
  have e : (b.β X).hom = z • (d.β X).hom := by
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Linear.smul_comp,
      Category.id_comp] using congrArg (· ≫ (d.β X).hom) h
  have sq : (b.β (X ⊗ X)).hom = z • z • (d.β (X ⊗ X)).hom := by
    rw [b.monoidal,d.monoidal,e]
    simp only [MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp,Linear.comp_smul]
  have w := b.naturality_assoc r.i (r.r ▷ A)
  rw [sq,Linear.smul_comp,Linear.smul_comp,Linear.comp_smul,Linear.comp_smul,
    d.naturality_assoc,← comp_whiskerRight,r.retract,id_whiskerRight,
    Category.comp_id,Category.comp_id,← e] at w
  have z1 : z = 1 := smul_left_injective k
    (show (b.β X).hom ≠ 0 from fun t => id_nonzero _ (by
      rw [← (b.β X).hom_inv_id,t,Limits.zero_comp]))
    (w.trans (one_smul k _).symm)
  rwa [z1,one_smul] at e

theorem halfBraiding_ext_simples {b d : HalfBraiding A}
    (h : ∀ i : SimpleClass C, (b.β i.rep).hom = (d.β i.rep).hom) : b = d := by
  apply CenterInduction.halfBraiding_ext
  intro Y
  apply Semisimple.map_ext_simple (tensorLeft A) (IsMultifusionCategory.semisimple k Y)
  intro i f
  change A ◁ f ≫ _ = A ◁ f ≫ _
  rw [b.naturality,d.naturality,h]

end CatLib.FusionCenter
