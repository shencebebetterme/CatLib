/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:13:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordDiagrams

/-! # Coherence and crossings on marked words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    [BraidedCategory C]
open scoped MonoidalCategory
variable {p : PivotalStructure C} {R : ExtraArrows C} {w : AbsoluteValue k ℝ≥0}

namespace Mark
variable {X Y Z : C} (A : Mark X) (B : Mark Y) (D : Mark Z)

theorem assoc :
    ((A.prod B).prod D).Good (A.prod (B.prod D)) p R w (α_ X Y Z).hom ∧
    (A.prod (B.prod D)).Good ((A.prod B).prod D) p R w (α_ X Y Z).inv := by
  obtain ⟨A,rfl⟩ := A
  obtain ⟨B,rfl⟩ := B
  obtain ⟨D,rfl⟩ := D
  simp only [Good,prod,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact ⟨.move (.assoc A B D),.move (.symm (.assoc A B D))⟩

theorem units :
    (unit.prod A).Good A p R w (λ_ X).hom ∧
    A.Good (unit.prod A) p R w (λ_ X).inv ∧
    (A.prod unit).Good A p R w (ρ_ X).hom ∧
    A.Good (A.prod unit) p R w (ρ_ X).inv := by
  obtain ⟨A,rfl⟩ := A
  simp only [Good,prod,unit,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact ⟨.move (.left A),.move (.symm (.left A)),.move (.right A),.move (.symm (.right A))⟩

theorem crossing :
    (A.prod B).Good (B.prod A) p R w (β_ X Y).hom ∧
    (A.prod B).Good (B.prod A) p R w (β_ Y X).inv := by
  obtain ⟨A,rfl⟩ := A
  obtain ⟨B,rfl⟩ := B
  simp only [Good,prod,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact ⟨.move (.braid A B),.move (.symm (.braid B A))⟩

end Mark
end CatLib.Frobenius.Contraction
