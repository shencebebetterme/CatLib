/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:56:44 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Compatible
public import CatLib.CategoryTheory.Monoidal.GrothendieckFaithful
public import CatLib.CategoryTheory.Semisimple.HomMultiplicity
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv

/-! # Object classes in the Grothendieck ring of a fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.GrothendieckRing

open CategoryTheory

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

theorem coord_of [Fintype (SimpleClass C)] (i : SimpleClass C) (X : C) :
    (simpleBasis k).coord i (of X) = (Module.finrank k (i.rep ⟶ X) : ℤ) := by
  classical
  rw [of_eq_sum_simples k X]
  simp only [← simpleBasis_apply k, map_sum, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_ite, smul_zero, zsmul_one,
    Int.cast_id, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Equality of effective classes detects isomorphism. -/
theorem of_eq_iff_iso {X Y : C} : of X = of Y ↔ Nonempty (X ≅ Y) := by
  refine ⟨fun e => ?_, fun ⟨u⟩ => of_iso u⟩
  let := SimpleClass.fintype k C
  let := AdmitsLocallyFinite.ofExisting k (C := C)
  let : HasSimpleBiproducts C :=
    ⟨fun X => (hasSimpleBiproduct_iff X).mpr (IsMultifusionCategory.semisimple k X)⟩
  apply TensorCategory.nonempty_iso_of_finrank_hom_eq k
  intro i
  exact_mod_cast (coord_of k i X).symm.trans
    ((congrArg ((simpleBasis k).coord i) e).trans (coord_of k i Y))

end CatLib.GrothendieckRing
