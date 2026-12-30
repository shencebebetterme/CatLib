/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:00:55 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimeOrbit
public import CatLib.FusionCategory.Pointed.CyclicAction
public import CatLib.TensorCategory.Deequivariantization.PrimeQuotient

/-! # A symmetry from a central embedding of prime index

If a central embedding has prime index and there are too few nonlinear
simples to cover the nontrivial quotient lines in pairs, then the
induced action moves a line by a square. This kills the associator class
and recovers a symmetry on the original tensor category.
-/

@[expose] public section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {H : Type} [Group H] [Fintype H]

theorem symmetric_of_prime_quotient {q : ℕ} (prime : q.Prime)
    (dim : fusionGlobalFPDim (C:=C) ℂ = (Nat.card H : ℝ) * q)
    (co : Nat.Coprime (Nat.card (Skeleton C)ˣ) q)
    (small : (Fintype.card (SimpleClass C) - Nat.card (Skeleton C)ˣ) * 2 < q - 1)
    (J : FDRep ℂ H ⥤ Center C) [J.Braided] [J.Additive] [J.Linear ℂ]
    [(J ⋙ Center.forget C).Full] [(J ⋙ Center.forget C).Faithful] :
    Nonempty (SymmetricCategory C) := by
  obtain ⟨D,cat,fus,act,tact,pt,card,E,_,⟨mon⟩⟩ := pointed_quotient_of_prime_index prime dim J
  rw [← card] at prime co small
  have move := EquivariantObject.exists_moved_square_of_card prime co small E
  obtain ⟨sym⟩ := CategoricalGroupAction.cyclic_symmetric H D prime pt move
  exact ⟨SymmetricCategory.ofFullyFaithful E.functor⟩

end CatLib.Deequivariantization
