/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:36:40 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Comparison
public import CatLib.TensorCategory.Condensation.ReverseLocal

/-! # The center of right modules with the negative relative tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Model k) (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

omit [IsAlgClosed k] [CharZero k] in
include h in
theorem Model.reverse_etale :
    IsConnectedEtaleAlgebraObject (C:=X.reverse.C) k A := by
  let := h.1.1
  exact ⟨⟨RightModules.commutative_reverse A, h.1.2⟩, h.2⟩

abbrev EquivModels (Y Z : Model k) := LinearBraidedEquivalence k Y.C Z.C

def Model.reverseCondensation :
    EquivModels (X.condense A h).reverse
      (X.reverse.condense A (X.reverse_etale A h)) := by
  letI := h.1.1
  letI := LocalModules.negativeLocalMonoidal A
  letI := LocalModules.negativeLocalBraiding A
  letI := reverseBraiding (LocalModules A)
  refine { equiv := LocalModules.reverseEquivalence A
           braided := LocalModules.reverseEquivalenceBraided A
           additive := ?_, linear := ?_ }
  · exact ⟨by intros; rfl⟩
  · exact ⟨by intros; rfl⟩

def Model.negativeProduct :
    letI := RightModules.negativeFusion k A h
    letI := (RightModules.negativeFusion k A h).rigid
    Product X (X.condense A h).reverse (center k (RightModules A)) := by
  let h' := X.reverse_etale A h
  letI := RightModules.negativeFusion k A h
  exact (X.reverse.condensationProduct A h').precompose
    (LinearBraidedEquivalence.refl (k:=k) (C:=X.C)) (X.reverseCondensation A h)

end CatLib.Witt
