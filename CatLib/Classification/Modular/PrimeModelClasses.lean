/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:06:21 +08:00
-/
module

public import CatLib.Classification.Modular.PrimeModel

/-! # Structural equivalence on the catalog of prime modular models

The choice of a based-ring identification is auxiliary. Each relation
compares the underlying categories with the indicated structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.PrimeModularRule.Model
open FusionTable

variable (a : PrimeModularRule)

def tensorSetoid : Setoid (Model a) :=
  Setoid.comap (fun P => P.toRealization) (Realization.tensorSetoid ℂ a.entry.laws)

def braidedSetoid : Setoid (Model a) :=
  Setoid.comap (fun P => P.toBraidedRealization) (BraidedRealization.braidedSetoid ℂ a.entry.laws)

def ribbonSetoid : Setoid (Model a) :=
  Setoid.comap (fun P => P.toRibbonRealization) (RibbonRealization.ribbonSetoid ℂ a.entry.laws)

variable {a} (P Q : Model a)

theorem tensorSetoid_iff : (tensorSetoid a).r P Q ↔ TensorCategory.IsTensorEquivalent ℂ P.C Q.C :=
  Realization.tensorSetoid_iff _ _

theorem braidedSetoid_iff : (braidedSetoid a).r P Q ↔ TensorCategory.IsBraidedEquivalent ℂ P.C Q.C :=
  BraidedRealization.braidedSetoid_iff _ _

theorem ribbonSetoid_iff :
    (ribbonSetoid a).r P Q ↔ TensorCategory.IsRibbonEquivalent ℂ P.ribbon.θ Q.ribbon.θ :=
  RibbonRealization.ribbonSetoid_iff _ _

end CatLib.PrimeModularRule.Model
