/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:40:07 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Classes
public import CatLib.QuantumTopology.MinimalExtension
public import CatLib.FusionCategory.ModularExtension.MinimalClasses
import CatLib.FusionCategory.ModularExtension.Relative.Torsor

/-! # Comparing the marked extension relations and their quotients -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory Fermionic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {B : SuperWitt.Model ℂ}

theorem equivalentExtension_iff {X Y : Witt.Model ℂ}
    (i : LinearBraidedEmbedding ℂ B.C X.C) (j : LinearBraidedEmbedding ℂ B.C Y.C) :
    CatLib.TensorCategory.IsEquivalentExtension i.F j.F ↔ i.Over j := by
  constructor
  · rintro ⟨F, b, he, ha, hl, t, ht⟩
    exact ⟨{ equiv := F.asEquivalence, braided := b, additive := ha, linear := hl }, t, ht⟩
  · rintro ⟨e, t, ht⟩
    exact ⟨e.equiv.functor, e.braided, inferInstance, e.additive, e.linear, t, ht⟩

/-- Forget the chosen categorical structures, retaining the given marking. -/
def minimalExtension (M : Extension B) : CatLib.TensorCategory.MinimalExtension B.C :=
  ⟨M.X.C, M.i.F, (isMinimalExtension_iff M.i).mpr M.minimal⟩

/-- The equivalence relation remembers the monoidal comparison of the markings. -/
theorem minimalClass_eq_iff (M N : Extension B) :
    (Quot.mk _ (minimalExtension M) : CatLib.TensorCategory.MinimalMext B.C) =
      Quot.mk _ (minimalExtension N) ↔ M.i.Over N.i :=
  CatLib.TensorCategory.MinimalMext.mk_eq_iff.trans (equivalentExtension_iff M.i N.i)

def minimalClass : Extension.Classes B → CatLib.TensorCategory.MinimalMext B.C :=
  Quotient.lift (fun M => Quot.mk _ (minimalExtension M)) fun M N h =>
    (minimalClass_eq_iff M N).mpr h

/-- Every representative lifts on its original category and its original
embedding. Choosing duals supplies the CatLib fusion structure. -/
theorem minimalExtension_surjective (B : SuperWitt.Model ℂ) :
    Function.Surjective (minimalExtension (B := B)) := by
  intro E
  obtain ⟨r⟩ := CatLib.AdmitsMultitensor.hasDuals (k := ℂ) (C := E.carrier)
  let := AdmitsFusion.withDuals ℂ E.carrier
  let := BraidedFusionCategory.ofExisting ℂ E.carrier
  let : Limits.HasFiniteBiproducts E.carrier := Abelian.hasFiniteBiproducts
  let X : Witt.Model ℂ := ⟨E.carrier, hasTrivialMugerCenter_iff_isMugerNondegenerate.mp E.isMinimalExtension.hasTrivialMugerCenter⟩
  let i : LinearBraidedEmbedding ℂ B.C X.C :=
    { F := E.ι, ff := Functor.FullyFaithful.ofFullyFaithful E.ι }
  exact ⟨⟨X, i, (isMinimalExtension_iff i).mp E.isMinimalExtension⟩, rfl⟩

/-- Equivalence of the two marked quotients. -/
def minimalClasses (B : SuperWitt.Model ℂ) :
    Extension.Classes B ≃ CatLib.TensorCategory.MinimalMext B.C :=
  Equiv.ofBijective minimalClass (by
    constructor
    · intro x y
      induction x using Quotient.ind with | _ M => ?_
      induction y using Quotient.ind with | _ N => ?_
      exact fun e => Extension.cls_eq_iff.mpr ((minimalClass_eq_iff M N).mp e)
    · intro x
      induction x using Quot.ind with | _ E => ?_
      obtain ⟨M, rfl⟩ := minimalExtension_surjective B E
      exact ⟨M.cls, rfl⟩)

@[simp] theorem minimalClasses_cls (M : Extension B) :
    minimalClasses B M.cls = Quot.mk _ (minimalExtension M) := rfl

end CatLib.QuantumTopology
