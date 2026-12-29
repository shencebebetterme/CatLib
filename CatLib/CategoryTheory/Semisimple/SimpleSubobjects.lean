/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:58:26 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.LinearAlgebra.Dimension.Finite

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

/-- For simple sources, positive multiplicity detects an actual retract. -/
theorem IsFiniteSemisimple.retract_iff_finrank_pos {D : Type*} [Category* D] [Abelian D]
    {Z U : D} [Simple Z] (hU : IsFiniteSemisimple U) (k : Type*) [Field k]
    [Module k (Z ⟶ U)] [Module.Finite k (Z ⟶ U)] :
    Nonempty (Retract Z U) ↔ 0 < Module.finrank k (Z ⟶ U) := by
  rw [Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨r⟩
    exact ⟨r.i,fun h => id_nonzero _ (by rw [← r.retract,h,zero_comp])⟩
  rintro ⟨f,nf⟩
  obtain ⟨g,h⟩ := hU.simple_map_retract nf
  exact ⟨⟨f,g,h⟩⟩

end CatLib
