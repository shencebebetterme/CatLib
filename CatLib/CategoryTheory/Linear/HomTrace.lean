/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:40:07 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Trace

/-! # Trace on a represented Hom space -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    (B : C) {X Y : C}

/-- The trace on Hom(B,X) of postcomposition by an endomorphism of X. -/
def homTrace (X : C) : (X ⟶ X) →ₗ[k] k :=
  (LinearMap.trace k (B ⟶ X)).comp (Linear.comp (S := k) B X X).flip

theorem homTrace_id (X : C) [Module.Finite k (B ⟶ X)] : homTrace k B X (𝟙 X) = (Module.finrank k (B ⟶ X) : k) := by
  change LinearMap.trace k _ (Linear.rightComp k B (𝟙 X)) = _
  rw [show Linear.rightComp k B (𝟙 X) = LinearMap.id from LinearMap.ext fun _ => Category.comp_id _,
    LinearMap.trace_id]

theorem homTrace_cyclic [Module.Finite k (B ⟶ X)] [Module.Finite k (B ⟶ Y)]
    (f : X ⟶ Y) (g : Y ⟶ X) :
    homTrace k B X (f ≫ g) = homTrace k B Y (g ≫ f) := by
  have comp {A L M : C} (u : A ⟶ L) (v : L ⟶ M) : Linear.rightComp k B (u ≫ v) =
      (Linear.rightComp k B v).comp (Linear.rightComp k B u) :=
    LinearMap.ext fun x => (Category.assoc x u v).symm
  change LinearMap.trace k _ (Linear.rightComp k B _) = LinearMap.trace k _ (Linear.rightComp k B _)
  rw [comp,comp,LinearMap.trace_comp_comm']

/-- Only the diagonal blocks contribute to the trace. -/
theorem homTrace_biproduct {J : Type*} [Fintype J] (V : J → C) [HasBiproduct V]
    [∀ Y : C, Module.Finite k (B ⟶ Y)] (f : ⨁ V ⟶ ⨁ V) :
    homTrace k B _ f = ∑ j, homTrace k B (V j) (biproduct.ι V j ≫ f ≫ biproduct.π V j) := by
  have split : f = ∑ j, biproduct.π V j ≫ (biproduct.ι V j ≫ f) := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp,biproduct.total,Category.id_comp]
  conv_lhs => rw [split,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [homTrace_cyclic,Category.assoc]

end CatLib
