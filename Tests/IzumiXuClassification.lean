/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:30:49 +08:00
-/
import CatLib.Classification.RankFour.IzumiXu.BothRows
import CatLib.Classification.RankFour.IzumiXu.Invariants

/-! # Tensor recognition at multiplicities three and six -/

open CategoryTheory CatLib CatLib.TensorCategory CatLib.IzumiXu
open CatLib.IzumiXu.Classification

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

example (s : Branch) (e : Label ≃ SimpleClass C) (t : categoryTable ℂ e = (row s).table) :
    ∃! b : Bool × Bool, IsTensorEquivalent ℂ (Galois.Space s (Galois.automorphism s b)) C :=
  exists_unique s e t

example : RankFour.Model.nearGroupC3Six.Represents C ↔
    ∃ σ : ℂ ≃+* ℂ, IsTensorEquivalent ℂ C (Galois.Space .six σ) :=
  represents_iff_model .six

example (s : Branch) (P Q : Solution s) [RigidCategory P.Space] [RigidCategory Q.Space] :
    IsTensorEquivalent ℂ P.Space Q.Space ↔ invariant s P = invariant s Q :=
  equivalent_iff P Q

example (s : Branch) : Function.Bijective (Galois.four s) := four_bijective s

example : Nat.card (Quotient (Galois.tensorRel .three)) = 4 := tensor_card .three

example : Nat.card (Quotient (Galois.tensorRel .six)) = 4 := tensor_card .six

example : Nat.card (Quotient familyRel) = 8 := family_card

#print axioms CatLib.IzumiXu.Classification.Double.Positioned.basic
#print axioms CatLib.IzumiXu.Classification.Double.gauge_of_matching
#print axioms CatLib.IzumiXu.Classification.exists_unique
#print axioms CatLib.IzumiXu.Classification.family_card
