/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.Monad.Bimodule
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

@[expose] public section
/-! # Separable monads, their identity bimodules and relative composites -/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

variable (B) in
/-- An object of the idempotent completion of `B`: a monad in `B` that is separable, that is,
whose multiplication has a section which is a map of bimodules.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.101
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25 -/
structure SeparableMonad where
  /-- The object that the monad lies on. -/
  obj : B
  /-- The 1-morphism of the monad. -/
  p : obj ⟶ obj
  /-- The unit and the multiplication, with the monad laws. -/
  [monObj : MonObj p]
  /-- A bimodule section of the multiplication exists; no section is part of the data. -/
  separable : CatLib.IsSeparableAlgebraObject p

/-- The monad structure of a separable monad. -/
instance (P : SeparableMonad B) : MonObj P.p := P.monObj

namespace MonadBimod

/-- The monad `p` as a `p`–`p`-bimodule, both actions being the multiplication: the identity
1-morphism of `p` in the idempotent completion.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.101
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25 -/
@[reducible]
def regular {a : B} (p : a ⟶ a) [MonObj p] : MonadBimod p p where
  X := p
  actDom := monadMul p
  actCod := monadMul p
  one_actDom := by erw [MonObj.one_mul p]; exact Iso.inv_hom_id _
  mul_actDom := MonObj.mul_assoc p
  actCod_one := by erw [MonObj.mul_one p]; exact Iso.inv_hom_id _
  actCod_assoc := by
    rw [show monadMul p ▷ p ≫ monadMul p = _ from MonObj.mul_assoc p]
    exact (Iso.inv_hom_id_assoc (α_ p p p) _).symm
  middle_assoc := MonObj.mul_assoc p

/-- `K` is the relative composite of a `p`–`q`-bimodule `M` and a `q`–`r`-bimodule `N` over the
section `Δ` of the monad in the middle: a splitting `π`, `ι` of the idempotent of the pair on
`M.X ≫ N.X` (which is `N ∘ M`), the outer monads acting on `K` through `ι` and `π`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.101
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25 -/
structure RelativeComposite {a b c : B} {p : a ⟶ a} [MonObj p] {q : b ⟶ b} [MonObj q]
    {r : c ⟶ c} [MonObj r] (Δ : CatLib.SeparabilitySection q) (M : MonadBimod p q)
    (N : MonadBimod q r) (K : MonadBimod p r) where
  /-- The projection onto the relative composite. -/
  π : M.X ≫ N.X ⟶ K.X
  /-- The inclusion of the relative composite. -/
  ι : K.X ⟶ M.X ≫ N.X
  /-- The inclusion is a section of the projection. -/
  ι_π : ι ≫ π = 𝟙 K.X
  /-- The two split the idempotent of the pair. -/
  π_ι : π ≫ ι = relIdem Δ M.toMonadLMod N.toMonadRMod
  /-- The first monad acts on the relative composite through `M`. -/
  actDom_eq : K.actDom = p ◁ ι ≫ (α_ p M.X N.X).inv ≫ M.actDom ▷ N.X ≫ π
  /-- The last monad acts on the relative composite through `N`. -/
  actCod_eq : K.actCod = ι ▷ r ≫ (α_ M.X N.X r).hom ≫ M.X ◁ N.actCod ≫ π

end MonadBimod

namespace MonadBimod

open SeparableMonad

end MonadBimod

end CategoryTheory.Bicategory
