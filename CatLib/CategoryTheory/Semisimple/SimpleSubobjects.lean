/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:58:26 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite

/-! # Simple subobjects of finite semisimple objects -/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A nonzero map from a simple into a finite semisimple object splits. -/
theorem IsFiniteSemisimple.simple_map_retract {D : Type*} [Category* D] [Abelian D] {Z U : D} [Simple Z]
    (hU : IsFiniteSemisimple U) {f : Z ⟶ U} (nf : f ≠ 0) : ∃ t : U ⟶ Z, f ≫ t = 𝟙 Z := by
  classical
  obtain ⟨n,A,hA,⟨e⟩⟩ := hU
  let π (i : Fin n) := e.hom ≫ biproduct.π A i
  have existsComp : ∃ i, f ≫ π i ≠ 0 := by
    by_contra! all
    apply nf
    apply (cancel_mono e.hom).mp
    apply biproduct.hom_ext
    intro j
    simpa only [Category.assoc, zero_comp] using all j
  obtain ⟨i,hi⟩ := existsComp
  let := hA i
  let := (isIso_iff_nonzero (f ≫ π i)).mpr hi
  exact ⟨π i ≫ inv (f ≫ π i),by rw [← Category.assoc, IsIso.hom_inv_id]⟩

end CatLib
