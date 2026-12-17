/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:58:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaHom
public import CatLib.TensorCategory.Module.FaithfulAction
public import CatLib.TensorCategory.Module.DoubleDualOrbit

/-! # A faithful test functor for Morita descent (EGNO 7.12.16)

An internal Hom out of a projective separator followed by a faithful
orbit gives a faithful module functor `A : N ⥤ M`. Its left adjoint `B`
is dense in the quotient sense: `B(A(n)) ⟶ n` is always epic. This
replaces the faithful orbit test in the double centralizer theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w z
section Finite

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]
    (N : Type z) [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]

/-- A faithful module category receives a faithful right-exact module functor
from any finite module category. -/
theorem exists_faithful_module_functor (faithful : IsFaithfulModuleCategory C M) :
    ∃ A : RightExactModuleFunctor C N M k, A.obj.toFunctor.Faithful := by
  obtain ⟨m, fm⟩ := faithful.exists_faithful_actionRight k
  obtain ⟨n, pn, sn⟩ := FiniteAbelianCategory.exists_projective_separator (C := N) k
  choose H rep using fun x : N => ModuleInternalHom.exists_rep (C := C) k n x
  let h := fun x => (rep x).some
  let T : RightExactModuleFunctor C N C k :=
    ⟨ModuleInternalHom.moduleFunctor h, ModuleInternalHom.preservesFiniteColimits_of_projective h,
      ModuleInternalHom.target_linear h k⟩
  let := ModuleInternalHom.faithful_of_separator h sn
  exact ⟨(postcompose N (orbitModuleFunctor (C := C) k m)).obj T,
    inferInstanceAs (ModuleInternalHom.functor h ⋙ actionRight C m).Faithful⟩

end Finite

variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    {A : RightExactModuleFunctor C N M k} {B : RightExactModuleFunctor C M N k}
    (d : AdjunctionData B A) [A.obj.toFunctor.Faithful]
    (P : Type*) [Category* P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]

include d in
/-- Precomposition with the left adjoint detects equivariant transformations:
right-exact functors preserve the epimorphic counit. -/
theorem precompose_faithful_of_adjunction : (precompose P B).Faithful where
  map_injective {F G} a b eq := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext n
    let : PreservesFiniteColimits F.obj.toFunctor := F.property.1
    let p : B.obj.toFunctor.obj (A.obj.toFunctor.obj n) ⟶ n := d.adj.counit.app n
    have : Epi p := d.adj.counit_epi_of_R_faithful _
    apply (cancel_epi (F.obj.toFunctor.map p)).mp
    have he : a.hom.hom.app (B.obj.toFunctor.obj (A.obj.toFunctor.obj n)) =
        b.hom.hom.app (B.obj.toFunctor.obj (A.obj.toFunctor.obj n)) :=
      congrArg (fun t => t.hom.hom.app (A.obj.toFunctor.obj n)) eq
    rw [a.hom.hom.naturality p, b.hom.hom.naturality p, he]

/-- Postcomposition with a faithful functor is faithful. -/
theorem postcompose_faithful_of_faithful : (postcompose P A).Faithful where
  map_injective {F G} a b eq := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext n
    apply A.obj.toFunctor.map_injective
    exact congrArg (fun t => t.hom.hom.app n) eq

/-- Postcomposing with `B` after `A` provides a covering family of right
exact module functors. -/
theorem postcompose_cover (F : RightExactModuleFunctor C P N k) :
    Epi ((d.postcomposeAdjunction P).counit.app F) := by
  let := postcompose_faithful_of_faithful (A := A) P
  exact (d.postcomposeAdjunction P).counit_epi_of_R_faithful F

/-- Each functor out of `N` is a quotient of one factoring through `M`. -/
theorem precompose_cover (F : RightExactModuleFunctor C N P k) :
    Epi ((d.precomposeAdjunction P).counit.app F) := by
  let := precompose_faithful_of_adjunction d P
  exact (d.precomposeAdjunction P).counit_epi_of_R_faithful F

end CatLib.DualModuleCategory
