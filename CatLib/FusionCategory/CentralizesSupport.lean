/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:36:38 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
public import CatLib.CategoryTheory.Monoidal.Centralizer.Tensor
public import CatLib.CategoryTheory.Monoidal.Centralizer.Closure

/-! # Testing centralization on the support of an object -/

public section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {X Y : C}

include k in
/-- To test whether `X` centralizes `Y`, it suffices to test each simple
class admitting a nonzero morphism to `Y`. -/
theorem centralizes_iff_forall_occurring :
    Centralizes X Y ↔ ∀ (i : SimpleClass C) (j : i.rep ⟶ Y), j ≠ 0 → Centralizes X i.rep := by
  constructor
  · intro h i j nz
    obtain ⟨t,ht⟩ := (IsMultifusionCategory.semisimple (k := k) Y).simple_map_retract nz
    exact (h.symm.of_retract ⟨j,t,ht⟩).symm
  · intro h
    obtain ⟨n,v,⟨m⟩⟩ := exists_rep_decomposition k Y
    refine (Centralizes.biproduct_right (fun j => (v j).rep) ?_).of_mono_right m.hom
    intro j
    let f := biproduct.ι (fun j => (v j).rep) j ≫ m.inv
    refine h (v j) f ?_
    intro z
    apply id_nonzero (v j).rep
    simpa [f] using (show f ≫ m.hom ≫ biproduct.π (fun j => (v j).rep) j = 0 by rw [z,zero_comp])

end CatLib
