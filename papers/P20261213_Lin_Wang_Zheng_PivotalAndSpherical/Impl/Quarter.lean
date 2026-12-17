/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.QuarterFusion
public import CatLib.FusionCategory.Sphericalization.QuarterDescent
public import CatLib.TensorCategory.Pivotal.Hierarchy

/-! # Adjoining a square root of the sign object

Lin, Wang and Zheng, [*Pivotal and spherical structures on fusion categories*](https://hexagonmath.org/pdf/2612.01691v2),
§3. A lift consists of an object and an isomorphism, hence belongs to the
maximum of the object and morphism universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinWangZheng
open CategoryTheory
universe u v

/-- Theorem 3.1. There is a pivotal fusion category of four times the rank
of `F` admitting a spherical structure exactly when `F` does. -/
theorem theorem_3_1 (F : Type u) [Category.{v} F] [FusionCategory ℂ F] :
    ∃ (P : Type (max u v)) (_ : Category.{v} P) (_ : PivotalFusionCategory ℂ P),
      Nat.card (SimpleClass P) = 4 * Nat.card (SimpleClass F) ∧
      (AdmitsSphericalStructure P ↔ AdmitsSphericalStructure F) := by
  let := SimpleClass.fintype ℂ F
  exact ⟨QuarterCover.Cover F, inferInstance,
    PivotalFusionCategory.ofPivotal ℂ (QuarterCover.pivotal F),
    QuarterCover.rank F, QuarterCover.spherical_iff⟩

/-- The construction in Corollary 3.2 applies to any nonpivotal fusion category. -/
theorem nonspherical_of_nonpivotal {F : Type u} [Category.{v} F] [FusionCategory ℂ F]
    (h : ¬ AdmitsPivotalStructure F) :
    ∃ (P : Type (max u v)) (_ : Category.{v} P) (_ : PivotalFusionCategory ℂ P),
      ¬ AdmitsSphericalStructure P := by
  obtain ⟨P,c,p,_,e⟩ := theorem_3_1 F
  exact ⟨P,c,p, fun s => h ⟨(e.mp s).choose⟩⟩

end CatLib.LinWangZheng
