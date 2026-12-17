/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:41:11 +08:00
-/
import CatLib.Models.TambaraYamagami.Commutativity

/-! The fusion rules of a nonabelian group have no compatible categorical
associator. The commutative structure recovered when one exists preserves
the original group operations definitionally. -/

open CatLib.TambaraYamagami

variable {A k : Type} [G : AddGroup A] [Fintype A] [DecidableEq A] [Field k]

example (h : ∃ a b : A, a + b ≠ b + a) : IsEmpty ((rules A).Associativity k) := by
  obtain ⟨a, b, hn⟩ := h
  exact ⟨fun D => hn (add_comm_of_associativity D a b)⟩

example (D : (rules A).Associativity k) : (addCommGroupOfAssociativity D).toAddGroup = G := rfl

example (D : (rules A).Associativity k) (a b : A)
    (h : ∀ y, associatorPairing D a y = associatorPairing D b y) : a = b :=
  associatorPairing_injective D (funext h)

#print axioms CatLib.FusionMultiplicity.Rules.Associativity.eq_of_proportional_rows
#print axioms CatLib.TambaraYamagami.associatorPairing_add_left
#print axioms CatLib.TambaraYamagami.associatorPairing_add_right
#print axioms CatLib.TambaraYamagami.associatorPairing_injective
#print axioms CatLib.TambaraYamagami.add_comm_of_associativity
#print axioms CatLib.TambaraYamagami.addCommGroupOfAssociativity
