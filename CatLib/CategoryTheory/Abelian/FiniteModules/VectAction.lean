/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The finitely generated modules over a finite-dimensional algebra as a bimodule category over
finite-dimensional vector spaces.
-/
public import CatLib.CategoryTheory.Abelian.FiniteModules.VectActionBasic
public import CatLib.TensorCategory.Module.MiddleAssociator

@[expose] public section
/-!
# The bimodule category of modules over an algebra, over vector spaces

Let `A` be a finite-dimensional algebra over a field `k`. The monoidal category
`FGModuleCat k` of finite-dimensional vector spaces acts on `FGModuleCat A` from the right
and from the left by `(M, V) ↦ M ⊗[k] V` (`vectRightAction`, `vectLeftAction`, in
`CatLib.CategoryTheory.Abelian.FiniteModules.VectActionBasic`).

* `vectBimoduleCategory k A`: the two actions commute, by the isomorphism
  `(M ⊗ V) ⊗ W ≅ (M ⊗ W) ⊗ V`, and make `FGModuleCat A` a bimodule category.

The structure is a definition, to be used as a local instance.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

universe w

namespace CatLib.FiniteModules

open ModuleCat

variable (k : Type w) [Field k] (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A]

attribute [local instance] vectRightAction vectLeftAction

/-- With the two actions of finite-dimensional vector spaces, the finitely generated modules
over a finite-dimensional algebra form a bimodule category: the middle associator
`(M ⊗ V) ⊗ W ≅ (M ⊗ W) ⊗ V` exchanges the two vector spaces. -/
@[reducible]
noncomputable def vectBimoduleCategory :
    BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} A) :=
  BimoduleCategory.ofMiddleAssoc (fun V M W => actSwapIso k M V W)
    (fun _ _ _ => actObj_hom_ext₂ k fun _ _ _ => rfl)
    (fun _ _ _ _ => actObj_hom_ext₂_tensor k fun _ _ _ _ => rfl)
    (fun _ _ _ _ => actObj_hom_ext_tensor₂ k fun _ _ _ _ => rfl)

end CatLib.FiniteModules
