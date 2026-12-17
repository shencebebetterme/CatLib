/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:26:27 +08:00
-/
module

public import CatLib.TensorCategory.Module.PrecompositionExact
public import CatLib.TensorCategory.Module.ReverseAlgebraModules
public import CatLib.TensorCategory.Module.RelativeDeligneAlgebra
public import CatLib.TensorCategory.Module.RelativeDeligneSource
public import CatLib.TensorCategory.Module.FiniteFunctorCategory

/-! # Finite relative Deligne products

Present the finite right and left module categories by algebras `A` and `B`.
Restriction of balanced functors along the two equivalences identifies the
relative product with `(A,B)`-bimodules. The latter are algebras for the
left action monad on right `B`-modules. Finiteness follows from the free
algebra on a projective separator twice. No semisimplicity is required.

See Douglas, Schommer-Pries and Snyder, *The balanced tensor product of
module categories*, Theorem 3.3 (1)–(2), arXiv:1406.4204.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
attribute [local instance] LeftActionModules.rightAction MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
universe v u w z vD uD
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
  [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]

/-- A finite right module category is linearly equivalent to `{}_A C` by
internal Hom from a projective separator, with action `(L,X) ↦ L ⊗ X`. -/
theorem exists_finite_leftAlgebraPresentation :
    ∃ A : Mon C, ∃ F : ModuleEquivalence Cᴹᵒᵖ M (LeftActionModules C A.X), F.toFunctor.Linear k := by
  obtain ⟨A, ⟨G⟩⟩ := ModuleInternalHom.exists_moduleEquivalence_of_finite (C := Cᴹᵒᵖ) (M := M) k
  let U := RightModules.unmopModuleEquivalence A.X
  let F : ModuleEquivalence Cᴹᵒᵖ M (LeftActionModules C A.X.unmop) := {
    toModuleFunctor := G.toModuleFunctor.comp U.toModuleFunctor
    isEquivalence := inferInstanceAs (G.toFunctor ⋙ U.toFunctor).IsEquivalence }
  let (m : LeftActionModules C A.X.unmop) : (actionRight Cᴹᵒᵖ m).Linear k := {
    map_smul f r := by
      apply Monad.Algebra.Hom.ext
      change m.A ◁ (r • f.unmop) = r • (m.A ◁ f.unmop)
      simp }
  exact ⟨(MonObj.mopEquiv C).inverse.obj A, F, ModuleFunctor.linearOfAction k F.toModuleFunctor⟩

variable {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
  [MonoidalLeftAction C N] [LinearModuleCategory C N k]

/-- Two finite linear module categories admit a finite relative product.
The universal pairing `M × N ⥤ {}_A C_B` sends `(m,n)` to `F(m) ⊗ G(n)`
for the presentations by left and right modules. -/
theorem exists_finite_bimoduleModel :
    ∃ A B : Mon C, FiniteAbelianCategory k (LeftActionModules (RightModules B.X) A.X) ∧
      Nonempty (RelativeDeligneTensorProduct.{vD,uD} (C := C) (M := M) (N := N)
        (P := LeftActionModules (RightModules B.X) A.X) k) := by
  obtain ⟨A,F,lin⟩ := exists_finite_leftAlgebraPresentation (C := C) (M := M) k
  obtain ⟨B,⟨G⟩⟩ := ModuleInternalHom.exists_moduleEquivalence_of_finite (C := C) (M := N) k
  let : G.toFunctor.Linear k := ModuleFunctor.linearOfAction k G.toModuleFunctor
  exact ⟨A, B, RightExactModuleFunctor.finiteBimodules k A B,
    ⟨(LeftActionModules.relativeDeligneBimodules k A B).ofSourceEquivalence F G⟩⟩

variable {P : Type (max u v)} [Category.{v} P] [Abelian P] [Linear k P]
  (T : RelativeDeligneTensorProduct.{v,max u v} (C := C) (M := M) (N := N) (P := P) k)

include T in
/-- For finite linear module categories, every model `P ≃ M ⊠_C N` in the
universe of internal bimodules is finite abelian. -/
theorem finiteAbelian : FiniteAbelianCategory k P := by
  obtain ⟨_,_,fin,⟨U⟩⟩ := exists_finite_bimoduleModel.{v,u,w,z,v,max u v}
    (C := C) (M := M) (N := N) k
  exact FiniteAbelianCategory.ofLinearEquivalence k (T.comparison U)

end CatLib.RelativeDeligneTensorProduct
