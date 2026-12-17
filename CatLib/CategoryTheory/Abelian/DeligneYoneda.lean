/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:20:17 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneGeneratorProbe
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! # Restricted Yoneda on a Deligne tensor product

A morphism of two objects is equivalently a linear natural transformation
between their Hom functors on exterior products. This is the Deligne
universal property applied to opposite vector spaces, followed by Yoneda.
No semisimplicity, projectivity, or finiteness of Hom spaces is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct

open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false

universe v l
variable {k : Type l} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)

/-- The Hom functor as a covariant, right exact functor to opposite vector spaces. -/
def homToOpposite (X : E) : RightExactLinearFunctor k E (ModuleCat.{v} k)ᵒᵖ := by
  let F := (linearYoneda k E).obj X
  let : PreservesFiniteLimits (F ⋙ forget (ModuleCat.{v} k)) :=
    inferInstanceAs (PreservesFiniteLimits (yoneda.obj X))
  let : PreservesFiniteLimits F :=
    preservesFiniteLimits_of_reflects_of_preserves F (forget (ModuleCat.{v} k))
  let := preservesFiniteColimits_rightOp F
  exact ⟨F.rightOp, inferInstanceAs (PreservesFiniteColimits F.rightOp),
    { map_smul f r := Quiver.Hom.unop_inj (F.map_smul r f.op) }⟩

/-- The restricted linear Yoneda functor. -/
abbrev exteriorYoneda (X : E) := T.tensor.obj.op ⋙ (linearYoneda k E).obj X

/-- Postcomposition on exterior-product Hom spaces. -/
def exteriorYonedaMap {X Y : E} (f : X ⟶ Y) : T.exteriorYoneda X ⟶ T.exteriorYoneda Y :=
  Functor.whiskerLeft _ ((linearYoneda k E).map f)

/-- A linear natural family of maps on exterior products comes from a unique morphism. -/
theorem existsUnique_exteriorYoneda {X Y : E} (a : T.exteriorYoneda X ⟶ T.exteriorYoneda Y) :
    ∃! f : X ⟶ Y, T.exteriorYonedaMap f = a := by
  obtain ⟨b, hb, hu⟩ := T.existsUnique_natTrans
    (G := homToOpposite (k := k) Y) (H := homToOpposite (k := k) X) a.rightOp
  let b' : (linearYoneda k E).obj X ⟶ (linearYoneda k E).obj Y := b.removeRightOp
  let f := (linearYoneda k E).preimage b'
  have hf : (linearYoneda k E).map f = b' := Functor.map_preimage _ _
  refine ⟨f, ?_, ?_⟩
  · apply NatTrans.ext
    funext Z
    change ((linearYoneda k E).map f).app _ = _
    rw [hf]
    exact congrArg Quiver.Hom.unop (NatTrans.congr_app hb Z.unop)
  · intro g hg
    have eq := hu ((linearYoneda k E).map g).rightOp (by
      apply NatTrans.ext
      funext Z
      exact congrArg (fun h => Quiver.Hom.op h) (NatTrans.congr_app hg (op Z)))
    apply (linearYoneda k E).map_injective
    rw [hf]
    apply NatTrans.ext
    funext Z
    exact congrArg Quiver.Hom.unop (NatTrans.congr_app eq Z.unop)

/-- Fully faithful restricted Yoneda, as a linear equivalence on the actual Hom spaces. -/
def exteriorYonedaEquiv (X Y : E) : (X ⟶ Y) ≃ₗ[k] (T.exteriorYoneda X ⟶ T.exteriorYoneda Y) :=
  LinearEquiv.ofBijective
    { toFun := T.exteriorYonedaMap
      map_add' := fun f g => by ext Z z; exact Preadditive.comp_add _ _ _ z f g
      map_smul' := fun r f => by ext Z z; exact Linear.comp_smul _ _ _ z r f }
    ⟨fun f g e => (T.existsUnique_exteriorYoneda (T.exteriorYonedaMap g)).unique e rfl,
      fun a => (T.existsUnique_exteriorYoneda a).exists⟩

end CatLib.DeligneTensorProduct
