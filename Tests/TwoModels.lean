/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:28:51 +08:00
-/
import CatLib.TwoCategory
import CatLib.Models.Ising.Fusion
import CatLib.Models.Fibonacci.Fusion
import CatLib.Models.SuperVectorSpaces
import CatLib.Models.FiniteGroupRepresentations.Fusion
import CatLib.Models.RepS3.Category
import CatLib.Models.SlTwo.SU2

/-! # Benchmarks for delooping and the regular module

Use the given braiding in the one-object construction. In the separate
module bicategory, check generation by the regular module and connectedness.
-/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory CatLib.SlTwo
namespace TwoModelTests

def Benchmark (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C] : Prop :=
  (∀ X Y : C, (Gray.Braided.unitTensor C).crossing X Y = BraidedCategory.braiding X Y) ∧
  Generates (ModCat.regular ℂ C) ∧ Connected (ModCat.{0,1} ℂ C)

theorem benchmark (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C] :
    Benchmark C :=
  ⟨Gray.Braided.crossing_eq C, ModCat.regular_generates ℂ C, ModCat.connected ℂ C⟩

theorem vect : Benchmark (FGModuleCat ℂ) := benchmark _
theorem super : Benchmark (SVec ℂ) := benchmark _
theorem parity : Benchmark (FDRep ℂ SuperVectorSpaces.ParityGroup.{0}) := benchmark _
theorem reps : Benchmark (FDRep ℂ RepS3.G) := benchmark _
theorem ising : Benchmark (Ising.Category) := benchmark _
theorem fib : Benchmark (Fibonacci.Category) := benchmark _
theorem levelFour : Benchmark (SU2 4) := benchmark _

def level (k : ℕ) := TwoVect.ofMultifusion ℂ (SU2 k)

theorem copies (k : ℕ) :
    Nonempty (DirectSum (fun _ : Fin (k+1) => TwoVect.vect ℂ) (level k)) :=
  (TwoVect.copies_vect_iff (level k) _).mpr (SU2.rank k)

theorem levelFour_hom_rank : Nat.card (SimpleClass (level 4 ⟶ level 4)) = 25 := by
  rw [TwoVect.rank_hom]
  change Nat.card (SimpleClass (SU2 4)) * Nat.card (SimpleClass (SU2 4)) = 25
  rw [SU2.rank]

#print axioms vect
#print axioms super
#print axioms parity
#print axioms reps
#print axioms ising
#print axioms fib
#print axioms levelFour
#print axioms copies
#print axioms levelFour_hom_rank

end TwoModelTests
