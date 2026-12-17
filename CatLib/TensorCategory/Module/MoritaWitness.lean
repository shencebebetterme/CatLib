/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:17:23 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence
public import CatLib.TensorCategory.Module.MoritaLinearEquivalence
public import CatLib.TensorCategory.Module.ExactModuleConverse
public import CatLib.TensorCategory.Module.GeneratorCriteria
public import CatLib.TensorCategory.Module.GrothendieckAction
public import CatLib.TensorCategory.Module.Indecomposable
public import CatLib.TensorCategory.Module.OrbitEnd

/-! # Finiteness and faithfulness of Morita witnesses (EGNO 7.12.18)

The scalar endomorphisms of the unit on the right identify with the
endomorphisms of the identity module functor. In particular, distinct
simple orbits cannot be separated by scalar functions. This argument uses
only the injectivity part of EGNO 7.12.6 and works over any ground field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false

namespace MoritaDualEquivalence
variable {k : Type*} [Field k] {C D M : Type*}
  [Category* C] [FiniteTensorCategory k C]
  [Category* D] [TensorCategory k D]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [LinearModuleCategory C M k] (e : MoritaDualEquivalence (C := C) (D := D) k M)

/-- The identity module functor has precisely the scalars as endomorphisms. -/
def identityEndEquiv : k ≃ₐ[k] End (ModuleFunctor.id C M) := by
  let F := mopFunctor D ⋙ e.equiv.functor
  let hF : F.FullyFaithful := ((mopEquiv D).trans e.equiv).fullyFaithfulFunctor
  let a : End (𝟙_ D) ≃ₐ[k] End (F.obj (𝟙_ D)) := {
    __ := hF.mulEquivEnd (𝟙_ D)
    map_add' f g := End.ext (F.map_add (f := f.asHom) (g := g.asHom))
    commutes' r := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      apply End.ext
      change F.map (r • 𝟙 (𝟙_ D)) = r • 𝟙 (F.obj (𝟙_ D))
      rw [F.map_smul, F.map_id] }
  let u : F.obj (𝟙_ D) ≅ 𝟙_ (DualModuleCategory C M k) :=
    (Functor.Monoidal.εIso e.equiv.functor).symm
  exact (((TensorCategory.unitEndEquiv (k := k) (C := D)).trans a).trans (endAlgEquivOfIso k u)).trans
    (DualModuleCategory.unitEndForget k)

include e

/-- A zero module category would have only one endomorphism of its identity functor. -/
theorem exists_nonzero : ∃ m : M, ¬ IsZero m := by
  by_contra! hz
  apply zero_ne_one (α := k)
  apply e.identityEndEquiv.injective
  apply End.ext
  apply ModuleFunctor.Hom.ext
  apply NatTrans.ext
  funext m
  exact (hz m).eq_of_src _ _

/-- A nonzero module object detects zero acting objects when the tensor unit is simple. -/
theorem faithful : IsFaithfulModuleCategory C M := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  obtain ⟨m, hm⟩ := e.exists_nonzero
  intro U _ _
  exact ⟨m, fun h => Simple.not_isZero U (actionRight_detects_zero (C := C) m hm U h)⟩

variable (h : IsExactModuleAction C M)

/-- Every scalar function on the orbits is constant, so there is at most one orbit. -/
theorem subsingleton_orbit : Subsingleton (ActionOrbit k h) := by
  classical
  let S := e.identityEndEquiv.symm.toAlgHom.comp (ModuleFunctor.orbitScalars k h)
  have inj : Function.Injective S :=
    e.identityEndEquiv.symm.injective.comp (ModuleFunctor.orbitScalars_injective k h)
  constructor
  intro i j
  let f : ActionOrbit k h → k := fun o => if o = i then 1 else 0
  have hf : algebraMap k (ActionOrbit k h → k) (S f) = f :=
    inj (S.commutes (S f))
  have hij : f i = f j := (congrFun hf.symm i).trans (congrFun hf j)
  by_contra ne
  simp [f, Ne.symm ne] at hij

include h

/-- Every pair of simple objects lies in the same action orbit. -/
theorem reachable (i j : SimpleClass M) : ActionReachable C i j :=
  Quotient.exact (show Quotient.mk (actionOrbitSetoid k h) i = Quotient.mk _ j from
    (e.subsingleton_orbit h).elim _ _)

/-- A Morita witness is indecomposable in the sense of EGNO 7.3.6. -/
theorem indecomposable_of_finiteTensor : IsIndecomposableModuleCategory k C M := by
  apply indecomposable_of_translate_hom
  intro X Y hx hy
  obtain ⟨i, _, _⟩ := (LocallyFinite.finite_length (k := k) X).exists_epi_simple hx
  let o := Quotient.mk (actionOrbitSetoid k h) i
  have all (Z : M) : actionComponent k h o Z := fun _ _ => (e.subsingleton_orbit h).elim _ _
  exact actionComponent.translate_hom k h o (all X) (all Y) hx hy

/-- A single orbit has finitely many simple classes when the acting category is finite.
Exactness supplies the projective presentations. -/
theorem finiteAbelian_of_finiteTensor : FiniteAbelianCategory k M := by
  obtain ⟨m, hm⟩ := e.exists_nonzero
  obtain ⟨i, _, _⟩ := (LocallyFinite.finite_length (k := k) m).exists_epi_simple hm
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  have hf : (Set.univ : Set (SimpleClass M)).Finite :=
    (LinearModuleCategory.finite_reachable (C := C) k i).subset (fun j _ => e.reachable h i j)
  let : Finite (SimpleClass M) := Set.finite_univ_iff.mp hf
  exact finiteAbelian_of_exactModuleAction k h

end MoritaDualEquivalence

universe uM vM

/-- EGNO 7.12.17 can always be witnessed by a finite faithful exact module category
in the very same object and morphism universes as the original witness. -/
theorem AreCategoricallyMoritaEquivalent.exists_finite_faithful
    {k : Type*} [Field k] {C D : Type*}
    [Category* C] [FiniteTensorCategory k C] [Category* D] [TensorCategory k D]
    (h : AreCategoricallyMoritaEquivalent.{uM,vM} k C D) :
    ∃ (M : Type uM) (_ : Category.{vM} M) (_ : Abelian M) (_ : Linear k M)
      (_ : MonoidalLeftAction C M),
      LinearModuleCategory C M k ∧ FiniteAbelianCategory k M ∧ IsExactModuleAction C M ∧
      IsFaithfulModuleCategory C M ∧ Nonempty (MoritaDualEquivalence (C := C) (D := D) k M) := by
  obtain ⟨M, c, a, l, act, lin, hm, ⟨e⟩⟩ := h
  exact ⟨M, c, a, l, act, lin, e.finiteAbelian_of_finiteTensor hm, hm, e.faithful, ⟨e⟩⟩

end CatLib
