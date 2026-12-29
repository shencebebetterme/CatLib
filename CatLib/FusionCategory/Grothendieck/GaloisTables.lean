/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:48:53 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable

/-! # Fusion rules under scalar conjugation

The simple classes and the Hom dimensions are unchanged. This is enough
to transfer a fusion-rule identification, even without a pivotal or
braided structure.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Scalar conjugation fixes the multiplication on the simple classes. -/
theorem conjugate_categoryRule (σ : k ≃+* k) :
    let t := categoryRule k C
    letI := FusionCategory.conjugate (C := C) σ
    categoryRule k C = t :=
  funext fun i => funext fun j => funext fun l =>
    conjugate_fusionMultiplicity σ i.rep j.rep l.rep

/-- An arbitrary numbering can be kept, including its unit label. -/
theorem conjugate_categoryTable (σ : k ≃+* k) {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    let t := categoryTable k e
    letI := FusionCategory.conjugate (C := C) σ
    categoryTable k e = t :=
  congrArg (fun N => FusionTable.reindex N e) (conjugate_categoryRule (C := C) σ)

end CatLib
