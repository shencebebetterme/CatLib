/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:55:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SlotBundles
public import CatLib.FusionCategory.Frobenius.PartialTrace
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension

/-! # Closing one edge of a single diagram

The scaled projector occurs once, on the closing strand. Cyclicity
then gives precisely the sum over a shared index.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    {T : Type} [Fintype T] {X Y Z : C}
open scoped MonoidalCategory

variable (p : PivotalStructure C) (F : X ⊗ Z ⟶ Y ⊗ Z)
    (c : 𝟙_ C ⟶ X) (r : Y ⟶ 𝟙_ C)

def closeRight : X ⟶ Y :=
  (ρ_ X).inv ≫ X ◁ η_ Z (Zᘁ) ≫ (α_ X Z (Zᘁ : C)).inv ≫ F ▷ (Zᘁ : C) ≫
    (α_ Y Z (Zᘁ : C)).hom ≫ Y ◁ pivotalCap p Z ≫ (ρ_ Y).hom

def tested : Z ⟶ Z :=
  (λ_ Z).inv ≫ c ▷ Z ≫ F ≫ r ▷ Z ≫ (λ_ Z).hom

theorem closeRight_test :
    c ≫ closeRight p F ≫ r = comparisonTrace k p.iso Z (tested F c r) • 𝟙 (𝟙_ C) := by
  have hr : closeRight p F ≫ r = actionPartialTrace p (F ≫ r ▷ Z ≫ (λ_ Z).hom) := by
    dsimp only [closeRight,actionPartialTrace,closeStrand]
    simp only [Category.assoc,← rightUnitor_naturality r,whisker_exchange_assoc r,
      ← associator_naturality_left_assoc r,comp_whiskerRight]
    monoidal
  rw [hr,actionPartialTrace_test,quantumDimension_asHom k]
  rfl

theorem tested_insert (u : Z ⟶ Z) :
    tested (F ≫ Y ◁ u) c r = tested F c r ≫ u := by
  simp only [tested,Category.assoc,whisker_exchange_assoc r u,leftUnitor_naturality]

theorem tested_term (v : 𝟙_ C ⟶ Z) (t : Z ⟶ 𝟙_ C) :
    v ≫ tested F c r ≫ t =
      ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ v)) ≫ F ≫ (r ⊗ₘ t) ≫ (λ_ (𝟙_ C)).hom := by
  simp only [tested,Category.assoc,leftUnitor_inv_naturality_assoc v,← tensorHom_def'_assoc,
    ← leftUnitor_naturality t,← tensorHom_def_assoc]

theorem loop_sum [IsAlgClosed k] (col : T → (𝟙_ C ⟶ Z)) (row : T → (Z ⟶ 𝟙_ C))
    (δ : k) (a : T → k)
    (ha : ∀ i, ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ col i)) ≫ F ≫ (r ⊗ₘ row i) ≫ (λ_ (𝟙_ C)).hom =
      a i • 𝟙 (𝟙_ C)) :
    c ≫ closeRight p (F ≫ Y ◁ (δ • ∑ i, row i ≫ col i)) ≫ r =
      (δ * ∑ i, a i) • 𝟙 (𝟙_ C) := by
  have hu : comparisonTrace k p.iso (𝟙_ C) (𝟙 _) = 1 := by
    change quantumDimension k (𝟙 _ ≫ p.iso.hom.app (𝟙_ C)) = _
    rw [Category.id_comp]
    exact pivotalDimension_unit_over k p
  rw [closeRight_test,tested_insert,Linear.comp_smul,Preadditive.comp_sum,map_smul,map_sum,
    smul_eq_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [← Category.assoc,comparisonTrace_cyclic, tested_term, ha, map_smul, hu,smul_eq_mul,mul_one]

end CatLib.Frobenius.Contraction
