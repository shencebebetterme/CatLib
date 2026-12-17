/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:08:53 +08:00
-/
module

public import CatLib.TwoCategory.Local.Equations

/-! # Simplicity in full subcategories closed under subobjects -/

@[expose] public section
namespace CatLib.TwoCategory.Local
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- Simple objects are detected in the ambient category. -/
theorem simple_iff {C : Type*} [Category* C] [Abelian C] (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]
    [P.IsClosedUnderFiniteProducts] (F : P.FullSubcategory) : Simple F ↔ Simple F.obj := by
  let : P.ι.PreservesMonomorphisms := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  constructor
  · intro h
    constructor
    intro Y f _
    let Y' : P.FullSubcategory := ⟨Y, P.prop_of_mono f F.property⟩
    let f' : Y' ⟶ F := P.homMk f
    let : P.ι.ReflectsMonomorphisms := Functor.reflectsMonomorphisms_of_faithful _
    let : Mono f' := P.ι.mono_of_mono_map (show Mono (P.ι.map f') from inferInstanceAs (Mono f))
    change IsIso (P.ι.map f') ↔ P.ι.map f' ≠ 0
    rw [isIso_iff_of_reflects_iso f' P.ι, ne_eq, P.ι.map_eq_zero_iff, Simple.mono_isIso_iff_nonzero]
  · exact fun h => @Functor.simple_of_simple_obj _ _ _ _ _ _ P.ι _ _ _ _ F h

end CatLib.TwoCategory.Local
