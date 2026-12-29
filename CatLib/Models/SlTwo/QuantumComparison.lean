/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:09:34 +08:00
-/
module

public import CatLib.Models.SlTwo.QuantumFusion
public import CatLib.Models.SlTwo.SU2
public import CatLib.CategoryTheory.Semisimple.SchurEquivalence
public import CatLib.CategoryTheory.Semisimple.SchurTensor

/-! # Comparing the quantum quotient with the SU(2) model

A linear equivalence sends Weyl objects to homogeneous lines. The fusion
rule gives a natural comparison of the two binary tensor products.
Compatibility with the Racah associator is a separate condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open CategoryTheory MonoidalCategory Limits SlTwo
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {q : ℂˣ} {ℓ : ℕ} (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2))
local notation "C" => Tilting.Quotient q

/-- The multiplicity spaces identify the quotient with the category
underlying the level ℓ model. -/
abbrev su2 : C ≌ SU2 ℓ := (generators h).comparison

def lineIso (a : SlTwo.Weight ℓ) :
    (su2 h).functor.obj (simpleObject h a) ≅ SU2.line ℓ a :=
  (generators h).comparison_obj a

variable [TensorStable (Tilting.qtrace q).relation]

def unitIso : 𝟙_ (SU2 ℓ) ≅ (su2 h).functor.obj (𝟙_ (C)) :=
  (lineIso h 0).symm ≪≫ (su2 h).functor.mapIso ((Tilting.project q).mapIso (zeroIso h))

/-- Comparing channels by their common highest weights. -/
def tensorLines (pos : 0 < ℓ) (a b : SlTwo.Weight ℓ) :
    SU2.line ℓ a ⊗ SU2.line ℓ b ≅
      (su2 h).functor.obj (simpleObject h a ⊗ simpleObject h b) := by
  let F := (su2 h).functor
  letI : F.Additive := inferInstanceAs (generators h).comparison.functor.Additive
  refine Nonempty.some ?_
  obtain ⟨B,e,⟨hb⟩⟩ := decomposition h pos a b
  rw [← e]
  exact ⟨SU2.tensorLines ℓ a b ≪≫
    biproduct.mapIso (fun i => (lineIso h i.val).symm) ≪≫
      (biproduct.uniqueUpToIso _ (isBilimitOfPreserves F hb)).symm⟩


/-- Naturality in both variables on the quantum quotient. -/
def tensorComparison (pos : 0 < ℓ) :
    curriedTensorPre (su2 h).functor ≅ curriedTensorPost (su2 h).functor := by
  let d := generators h
  let F := (su2 h).functor
  letI : F.Additive := inferInstanceAs d.comparison.functor.Additive
  letI : F.Linear ℂ := inferInstanceAs (d.comparison.functor.Linear ℂ)
  exact d.tensorComparison F fun a b =>
    tensorIso (lineIso h a) (lineIso h b) ≪≫ tensorLines h pos a b

end CatLib.QuantumSL2.Weyl
