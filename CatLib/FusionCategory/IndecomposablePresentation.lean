/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:29:15 +08:00
-/
module

public import CatLib.FusionCategory.SimpleModuleGenerator
public import CatLib.FusionCategory.ModuleIndecomposable
public import CatLib.FusionCategory.ModuleResize
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition
public import CatLib.FusionCategory.Witt.InternalEndSeparability
public import CatLib.TensorCategory.Module.CanonicalDimension

/-! # Connected presentations of indecomposable module categories

Following Ostrik, *Module categories, weak Hopf algebras and modular invariants*,
§3.3, Theorem 1, evaluate internal Hom out of a simple object `i`. Its endomorphism
algebra is connected and separable, so this presentation also gives the converse.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom
open CategoryTheory MonoidalCategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe v
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  (C M : Type*) [Category.{v} C] [FusionCategory k C]
  [Category* M] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k]

/-- Nonzero semisimple indecomposable module categories are precisely
`C_A` for connected separable algebras `A`, up to linear module equivalence.
After resizing Hom spaces, the forward functor sends `n ↦ [i,n]` with `A = [i,i]` for a simple `i`. -/
theorem indecomposable_iff_connected_presentation :
    (Nonempty (SimpleClass M) ∧ (∀ n : M, IsFiniteSemisimple n) ∧
      IsIndecomposableSemisimpleAction (C := C) (M := M)) ↔
    ∃ A : Mon C, IsSeparableAlgebraObject A.X ∧ Module.finrank k (𝟙_ C ⟶ A.X) = 1 ∧
      ∃ E : ModuleEquivalence C M (RightModules A.X), E.toFunctor.Linear k := by
  constructor
  · rintro ⟨nz,ss,irr⟩
    let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
    let := irr.finiteAbelian ss k (IsMultifusionCategory.semisimple (k := k))
    let : Small.{v} k := small_of_injective (IsTensorCategory.unit_scalars (k := k) (C := C)).injective
    obtain ⟨N,_,_,_,_,_,_,S,_,sN,irrN⟩ := LinearAction.resize_semisimple.{v} k C M ss irr
    let : S.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
    obtain ⟨i⟩ := nz.map (SimpleClass.equivOfEquivalence S.toFunctor.asEquivalence).symm
    choose H rep using fun n : N => exists_rep (C := C) k i.rep n
    let h (n : N) := (rep n).some
    let E := S.inverse.trans (reconstructionFromSimple sN irrN i h)
    exact ⟨endAlgebra (h i.rep), separable_endAlgebra k h sN,
      CanonicalAlgebra.connected_internalEnd k (h i.rep), E,
      ModuleFunctor.linearOfAction k E.toModuleFunctor⟩
  · rintro ⟨A,sep,dim,E,_⟩
    have ss := RightModules.semisimple_of_fusion k sep
    let reg := RightModules.regular A.X
    let : Simple reg := RightModules.simple_regular_of_finrank_one k A.X (ss _) dim
    let := simple_obj E.inverse.toFunctor reg
    let e := E.toFunctor.asEquivalence
    let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
    exact ⟨⟨SimpleClass.of (E.inverse.toFunctor.obj reg)⟩, isFiniteSemisimple_of_equivalence e ss,
      E.indecomposable_of_equivalence ss
        (RightModules.indecomposable_of_separable_of_finrank_one k A.X sep dim)⟩

end CatLib.ModuleInternalHom
