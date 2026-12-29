/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:25:08 +08:00
-/
module

public import CatLib.Classification.Modular.StandardClasses
public import CatLib.Classification.Modular.SmallRankBraided

/-!
# When the braided and modular classifications count the same classes

A braided class of modular categories is determined by its underlying
nondegenerate braided class. A class occurs in this image exactly when
it admits a ribbon. Equality of the two finite counts detects this
property for every category at the given rank.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {n : ℕ}

namespace ModularRankModel

/-- Forget the existence witness, having already identified all equivalent braidings. -/
def admitBraided : BraidedClasses.{u} n ↪ BraidedRankModel.Nondegenerate.Classes.{u,0} n where
  toFun := Quotient.map toNondegenerate (fun _ _ h => h)
  inj' := by
    rintro x y h
    obtain ⟨P,rfl⟩ := Quotient.exists_rep x
    obtain ⟨Q,rfl⟩ := Quotient.exists_rep y
    have e := Quotient.exact
      (show Quotient.mk (BraidedRankModel.Nondegenerate.braidedSetoid n) (toNondegenerate P) =
        Quotient.mk _ (toNondegenerate Q) from h)
    exact Quotient.sound e

theorem admitBraided_range (P : BraidedRankModel.Nondegenerate.{u,0} n) :
    Quotient.mk (BraidedRankModel.Nondegenerate.braidedSetoid n) P ∈ Set.range admitBraided ↔
      Nonempty (RibbonStructure P.val.carrier) := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨Q,rfl⟩ := Quotient.exists_rep x
    obtain ⟨E⟩ := Quotient.exact
      (show Quotient.mk (BraidedRankModel.Nondegenerate.braidedSetoid n) (toNondegenerate Q) =
        Quotient.mk _ P from h)
    exact ⟨Q.twist.pullback E.symm.equiv.functor⟩
  · rintro ⟨r⟩
    obtain ⟨Q,E,_⟩ := exists_model_in.{u} (r.isModular_of_isMugerNondegenerate ℂ P.property)
      P.val.rank
    exact ⟨Quotient.mk _ Q,Quotient.sound ⟨E⟩⟩

theorem card_braided_le (n : ℕ) :
    Nat.card (BraidedClasses.{u} n) ≤ Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,0} n) := by
  let := BraidedRankModel.Nondegenerate.finite_classes.{u,0} n
  exact Nat.card_le_card_of_injective _ admitBraided.injective

theorem card_braided_eq_iff (n : ℕ) :
    Nat.card (BraidedClasses.{u} n) = Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,0} n) ↔
      ∀ P : BraidedRankModel.Nondegenerate.{u,0} n, Nonempty (RibbonStructure P.val.carrier) := by
  let := BraidedRankModel.Nondegenerate.finite_classes.{u,0} n
  refine ⟨fun h P => (admitBraided_range P).mp ?_, fun h =>
    Nat.card_congr (underlyingBraidedEquiv h)⟩
  exact ((Nat.bijective_iff_injective_and_card (admitBraided (n := n))).mpr
    ⟨admitBraided.injective,h⟩).2 _

/-- Discarding the twist and identifying equivalent braidings have the same image. -/
theorem forgetRibbon_range (n : ℕ) :
    Set.range (forgetRibbon.{u} (n := n)) =
      Set.range (admitBraided.{u} (n := n)) := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨P,rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk _ P,rfl⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨P,rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk _ P,rfl⟩

/-- Forgetting the ribbon is onto precisely when every nondegenerate
braided category of the given rank carries at least one ribbon. -/
theorem forgetRibbon_surjective_iff (n : ℕ) :
    Function.Surjective (forgetRibbon.{u} (n := n)) ↔
      ∀ P : BraidedRankModel.Nondegenerate.{u,0} n, Nonempty (RibbonStructure P.val.carrier) := by
  change (∀ x, x ∈ Set.range (forgetRibbon.{u} (n := n))) ↔ _
  rw [forgetRibbon_range,Quotient.forall]
  exact forall_congr' admitBraided_range

end ModularRankModel
end CatLib
