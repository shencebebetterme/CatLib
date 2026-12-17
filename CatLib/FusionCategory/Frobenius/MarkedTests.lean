/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:11:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedHom

/-! # Ribbon tests in arbitrary word bases -/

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
open Module Bundle
variable [IsAlgClosed k] {X Y U V : C} {n m l : ℕ}

namespace Mark
variable (A : Mark X) (B : Mark Y) (D : Mark U) (E : Mark V)
    (a : Basis (Fin n) k (X ⟶ Y))

theorem composition (b : Basis (Fin m) k (Y ⟶ U)) (z : Basis (Fin l) k (X ⟶ U)) :
    ∃ F, Expansion p R w (.prod (channel p A B a).tag (channel p B D b).tag)
        (channel p A D z).tag F ∧
      ∀ i j t, joinCols ((channel p A B a).col i) ((channel p B D b).col j) ≫ F ≫
        (channel p A D z).row t = z.repr (a i ≫ b j) t • 𝟙 (𝟙_ C) := by
  obtain ⟨A,rfl⟩ := A
  obtain ⟨B,rfl⟩ := B
  obtain ⟨D,rfl⟩ := D
  refine ⟨_,Expansion.composeHom A B D,fun i j t => ?_⟩
  change joinCols (bent (a i)) (bent (b j)) ≫ _ ≫ bentRow p (dualRow p z t) = _
  rw [← Category.assoc,composeHom_bent,bent_comp_row k,dualRow_spec]

theorem parallel (b : Basis (Fin m) k (U ⟶ V)) (z : Basis (Fin l) k (X ⊗ U ⟶ Y ⊗ V)) :
    ∃ F, Expansion p R w (.prod (channel p A B a).tag (channel p D E b).tag)
        (channel p (A.prod D) (B.prod E) z).tag F ∧
      ∀ i j t, joinCols ((channel p A B a).col i) ((channel p D E b).col j) ≫ F ≫
        (channel p (A.prod D) (B.prod E) z).row t = z.repr (a i ⊗ₘ b j) t • 𝟙 (𝟙_ C) := by
  obtain ⟨A,rfl⟩ := A
  obtain ⟨B,rfl⟩ := B
  obtain ⟨D,rfl⟩ := D
  obtain ⟨E,rfl⟩ := E
  obtain ⟨F,hF,hf⟩ := tensorHom_model (p := p) (R := R) (w := w) A B D E
  refine ⟨F,hF,fun i j t => ?_⟩
  change joinCols (bent (a i)) (bent (b j)) ≫ F ≫ bentRow p (dualRow p z t) = _
  rw [← Category.assoc,hf,bent_comp_row k,dualRow_spec]

variable (b : Basis (Fin m) k (Y ⟶ X))

theorem trace :
    ∃ F, Expansion p R w (.prod (channel p A B a).tag (channel p B A b).tag) .one F ∧
      ∀ i j, joinCols ((channel p A B a).col i) ((channel p B A b).col j) ≫ F =
        comparisonTrace k p.iso X (a i ≫ b j) • 𝟙 (𝟙_ C) := by
  obtain ⟨A,rfl⟩ := A
  obtain ⟨B,rfl⟩ := B
  exact ⟨_,(Expansion.composeHom A B A).comp (.pure (.close A)),
    fun i j => traceHom_bent p (a i) (b j)⟩

theorem inverse :
    ∃ F, Expansion p R w .one (.prod (channel p A B a).tag (channel p B A b).tag) F ∧
      ∀ i j, F ≫ ((channel p A B a).row i ⊗ₘ (channel p B A b).row j) ≫
        (λ_ (𝟙_ C)).hom = (a.tensorProduct b).repr (inversePairing p a) (i,j) • 𝟙 (𝟙_ C) := by
  obtain ⟨A,rfl⟩ := A
  obtain ⟨B,rfl⟩ := B
  refine ⟨_,Expansion.inverseCup p A B,fun i j => ?_⟩
  rw [inversePairing_coord p a b a i j (dualRow p b j) (fun g => dualRow_spec p b g j),
    ← dualRow_spec p a]
  exact inverseCup_test p _ _

end Mark
end CatLib.Frobenius.Contraction
