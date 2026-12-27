/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:11:38 +08:00
-/
module

public import CatLib.FusionCategory.MugerDoubleCentralizer
public import CatLib.FusionCategory.Dimension.MugerDecomposition
public import CatLib.TensorCategory.Crossed.NeutralCenter

/-! # Nondegeneracy of fusion subcategories (EGNO §§8.20–8.21) -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace CatLib.ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
local notation "Sub" => ClosedSimpleClasses k C

/-- EGNO 8.20.10. The transparent simples of a fusion subcategory are exactly
its simple classes lying in the ambient centralizer. -/
theorem nondegenerate_iff_inf_centralizer :
    IsMugerNondegenerate S.Category ↔ S ⊓ S.centralizer = trivial k := by
  constructor
  · intro nd
    exact le_antisymm (fun i hi => eq_unit_of_mem_centralizer nd i hi.1 hi.2) (trivial_le _)
  intro h
  let := S.fusionCategory
  let := BraidedFusionCategory.ofExisting k S.Category
  apply (isMugerNondegenerate_iff k).mpr
  intro i hi
  apply S.simpleEquiv.injective
  apply Subtype.ext
  rw [S.unit_label]
  have trans := (transparent_iff_simple k i.rep).mpr hi
  have mem : S.centralizer.mem (S.simpleEquiv i).val := by
    rw [S.simpleEquiv_val]
    let := S.simple_underlying i.rep
    intro Y hy
    let Z : S.Category := ⟨Y, hy⟩
    have hc : Centralizes i.rep.obj Y := congrArg S.property.ι.map (trans Z (by trivial))
    exact (hc.symm.of_mono_right (SimpleClass.repOfIso i.rep.obj).hom).symm
  exact (show S ⊓ S.centralizer ≤ trivial k from le_of_eq h) ⟨(S.simpleEquiv i).property, mem⟩

variable [CharZero k]

/-- EGNO 8.21.1(ii). Containing all transparent simples removes the extra
summand in the general double centralizer formula. -/
theorem doubleCentralizer_of_contains_center (h : (⊤ : Sub).centralizer ≤ S) :
    S.centralizer.centralizer = S :=
  S.doubleCentralizer.trans (sup_eq_left.mpr h)

/-- EGNO 8.21.4(ii). If `S` is nondegenerate, its centralizer has the same
transparent objects as the ambient category. -/
theorem nondegenerate_centralizer_iff (nd : IsMugerNondegenerate S.Category) :
    IsMugerNondegenerate S.centralizer.Category ↔ IsMugerNondegenerate C := by
  let := S.fusionCategory
  let := S.centralizer.fusionCategory
  let := BraidedFusionCategory.ofExisting k S.centralizer.Category
  rw [← TensorCategory.isNondegenerate_iff_isMugerNondegenerate k C,
    ← TensorCategory.isNondegenerate_iff_isMugerNondegenerate k S.centralizer.Category]
  exact (S.multiplication_factorization nd (FusionCategory.intrinsicDim_ne_zero k S.Category)).2.symm

end CatLib.ClosedSimpleClasses
