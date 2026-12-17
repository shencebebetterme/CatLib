/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:17:13 +08:00
-/
import CatLib.TwoCategory.Omega
import CatLib.TwoCategory.Single
import CatLib.TwoCategory.Rewriting
import CatLib.TwoCategory.Gray.Delooping
import CatLib.Models.Ising.Fusion
import CatLib.Models.Fibonacci.Fusion

/-! # Tests for fusion endomorphisms, condensing generators and braided delooping -/

open CategoryTheory Bicategory CatLib CatLib.TwoCategory
open scoped MonoidalCategory
noncomputable section

section Mates
variable (k : Type*) [Field k] {B : Type*} [Bicategory B]
    [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B]
    {X Y Z W : B} {l : X ⟶ Y} {r : Y ⟶ X} {m : Z ⟶ W} {n : W ⟶ Z}
    (a : Bicategory.Adjunction l r) (b : Bicategory.Adjunction m n)

example (s : X ⟶ Z) (t : Y ⟶ W) (u v : s ≫ m ⟶ l ≫ t) (c : k) :
    mateEquiv a b (c • u + v) = c • mateEquiv a b u + mateEquiv a b v := by
  let M := mateLinearEquiv k a b s t
  exact (M.map_add _ _).trans (congrArg (· + M v) (M.map_smul c u))

example (f g : X ⟶ Y) (p q : Y ⟶ Z) (u : f ⟶ g) (v : p ⟶ q) (c : k) :
    horizontal (c • u) v = c • horizontal u v :=
  LinearMap.congr_fun ((horizontalLinear k f g p q).map_smul c u) v

end Mates

section Generator
variable (k : Type*) [Field k] [IsAlgClosed k] {B : Type*} [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)] [FiniteSemisimple k B]

example (h : Connected B) (I : B) [SimpleObject I] (T : Gray.UnitTensor B I) (Y : B) :
    ∃ (n : ℕ) (P : B), Nonempty (TwoCategory.DirectSum (fun _ : Fin n => I) P) ∧
      Nonempty (Condensation P Y) := (connected_unit k T h).1 Y

example {I : B} [SimpleObject I] (T : Gray.UnitTensor B I) :
    letI := endRigid I
    IsFusionCategory k (EndMonoidal I) := (omega_braided_fusion k T).1

end Generator

example : LocallyFiniteSemisimple ℂ (MonoidalSingleObj Ising.Category) := inferInstance
example : HasAdjoints (MonoidalSingleObj Fibonacci.Category) := inferInstance

example (X Y : Ising.Category) :
    (Gray.Braided.unitTensor Ising.Category).crossing X Y = BraidedCategory.braiding X Y :=
  Gray.Braided.crossing_eq _ _ _

example (X Y : Fibonacci.Category) :
    (Gray.Braided.unitTensor Fibonacci.Category).crossing X Y = BraidedCategory.braiding X Y :=
  Gray.Braided.crossing_eq _ _ _

#print axioms TwoCategory.horizontal_comp
#print axioms TwoCategory.horizontalLinear
#print axioms TwoCategory.mateLinearEquiv
#print axioms TwoCategory.DirectSum.identityRetract
#print axioms TwoCategory.DirectSum.condensation
#print axioms TwoCategory.generates_of_simples
#print axioms TwoCategory.exists_multifusion_generator
#print axioms TwoCategory.simple_generates
#print axioms TwoCategory.simple_iff_end_fusion
#print axioms TwoCategory.omega_braided_fusion
#print axioms TwoCategory.connected_unit
