/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 04:21:38 +08:00
-/
module

public import CatLib.FusionCategory.BraidedEmbedding
public import CatLib.CategoryTheory.Monoidal.Centralizer.Muger

/-! # Minimality of a marked braided extension -/

@[expose] public section
namespace CatLib.LinearBraidedEmbedding
open CategoryTheory
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

/-- The marked copy of the source is precisely the centralizer in the target of
the image of its Müger center. Nondegeneracy of the ambient category is separate. -/
abbrev IsMinimal (i : LinearBraidedEmbedding k C D) : Prop :=
  braidedCentralizer ((mugerCenter C).map i.F) = i.F.essImage

end CatLib.LinearBraidedEmbedding
