/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Semisimplicity

/-! # The central Maschke splitting by regular trace -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CatLib CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section Trace

variable {D : Type*} [Category* D] [MonoidalCategory D] [RigidCategory D]

/-- The trace functional obtained by closing the second input of a
multiplication. No naturality or monoidality of the map to the double
dual is required. -/
def regularTrace {A : D} (v : A ⟶ (doubleDual D).obj A) (m : A ⊗ A ⟶ A) : A ⟶ 𝟙_ D :=
  (ρ_ A).inv ≫ A ◁ (η_ A (Aᘁ)) ≫ (α_ A A (Aᘁ)).inv ≫ m ▷ (Aᘁ) ≫
    v ▷ (Aᘁ) ≫ ε_ (Aᘁ) ((Aᘁ)ᘁ)

/-- Evaluate the regular trace on a specified left action. -/
theorem regularTrace_action {A : D} (v : A ⟶ (doubleDual D).obj A)
    (i : 𝟙_ D ⟶ A) (m : A ⊗ A ⟶ A) (u : A ⟶ A)
    (hm : i ▷ A ≫ m = (λ_ A).hom ≫ u) :
    i ≫ regularTrace v m = (leftQuantumTrace (u ≫ v)).asHom := by
  let cap := v ▷ (Aᘁ : D) ≫ ε_ (Aᘁ : D) ((Aᘁ : D)ᘁ)
  unfold regularTrace
  change _ = η_ A (Aᘁ) ≫ (u ≫ v) ▷ (Aᘁ) ≫ ε_ (Aᘁ) ((Aᘁ)ᘁ)
  calc
    _ = η_ A (Aᘁ) ≫ (λ_ (A ⊗ Aᘁ)).inv ≫ (α_ (𝟙_ D) A (Aᘁ)).inv ≫
        (i ▷ A ≫ m) ▷ (Aᘁ) ≫ cap := by
          rw [comp_whiskerRight]
          slice_lhs 1 3 => rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange]
          monoidal
    _ = _ := by rw [hm]; dsimp only [cap]; monoidal

/-- Closing one strand of multiplication sends the algebra unit to the
pivotal dimension of the algebra object. Only the left unit axiom is needed. -/
theorem regular_trace_unit {A : D} (v : A ⟶ (doubleDual D).obj A) (i : 𝟙_ D ⟶ A) (m : A ⊗ A ⟶ A)
    (hm : i ▷ A ≫ m = (λ_ A).hom) :
    ∃ f : A ⟶ 𝟙_ D, i ≫ f = (leftQuantumTrace v).asHom := by
  exact ⟨regularTrace v m, by simpa using regularTrace_action v i m (𝟙 A) (by simpa using hm)⟩

omit [RigidCategory D] in
private theorem tensor_counit_left_unit {A : D} (i : 𝟙_ D ⟶ A) (ε : A ⟶ 𝟙_ D)
    (h : i ≫ ε = 𝟙 (𝟙_ D)) :
    i ▷ A ≫ (ε ⊗ₘ ε) ≫ (λ_ (𝟙_ D)).hom = (λ_ A).hom ≫ ε := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, h]
  simp

end Trace

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsMultifusionCategory k C] [Fintype (SimpleClass C)]

attribute [local instance] centerRigid

/-- Multiplication of the induction of the unit, defined directly by adjunction. -/
theorem induction_multiplication :
    let A := (inductionAdjunction (C := C) k).1.obj (𝟙_ C)
    ∃ m : A ⊗ A ⟶ A, inductionUnit (C := C) k ▷ A ≫ m = (λ_ A).hom ∧
      m.f ≫ endCounit k (𝟙_ C) =
        (endCounit k (𝟙_ C) ⊗ₘ endCounit k (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by
  intro A
  let a := (inductionAdjunction (C := C) k).2
  let ε := a.counit.app (𝟙_ C)
  let m := (a.homEquiv (A ⊗ A) (𝟙_ C)) ((ε ⊗ₘ ε) ≫ (λ_ (𝟙_ C)).hom)
  have tri : (inductionUnit (C := C) k).f ≫ ε = 𝟙 _ :=
    a.left_triangle_components (𝟙_ (Center C))
  have hm : m.f ≫ ε = (ε ⊗ₘ ε) ≫ (λ_ (𝟙_ C)).hom := (a.homEquiv _ _).symm_apply_apply _
  have he : ε = endCounit k (𝟙_ C) := by
    change 𝟙 _ ≫ endCounit k _ = _
    simp
  refine ⟨m, (a.homEquiv _ _).symm.injective ?_, by rw [← he]; exact hm⟩
  change ((inductionUnit k).f ▷ A.1 ≫ m.f) ≫ ε = (λ_ A.1).hom ≫ ε
  rw [Category.assoc, hm]
  exact tensor_counit_left_unit (D := C) _ ε tri

theorem induction_left_unit :
    let A := (inductionAdjunction (C := C) k).1.obj (𝟙_ C)
    ∃ m : A ⊗ A ⟶ A, inductionUnit (C := C) k ▷ A ≫ m = (λ_ A).hom := by
  obtain ⟨m,h,_⟩ := induction_multiplication (C := C) k
  exact ⟨m,h⟩

end CatLib.FusionCenter
