/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:08:59 +08:00
-/
module

public import CatLib.Models.WZW.AllTypes

@[expose] public section

/-! # WZW multiplicities in simple-class representatives -/

noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Verlinde's formula evaluated on representatives, without having to
transport along three choices of isomorphism to the model lines. -/
theorem quantumModel_rep_finrank (t : DynkinType) (k : ℕ) (a b c : Weight t k) :
    let e := (quantumModel t k).labels
    (Module.finrank ℂ ((e c).rep ⟶ (e a).rep ⊗ (e b).rep) : ℂ) = t.verlinde k a b c :=
  (t.categorical_verlinde k (RibbonCategory.ribbon (C := W t k))
    (quantumModel t k).labels (quantumModel_labels_vacuum t k) _
    (fun i j => congrFun (congrFun (quantumModel_normalizedS t k) i) j) a b c).symm

end CatLib.WZW
