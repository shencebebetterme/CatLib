/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:11:49 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Local
public import CatLib.TwoCategory.Gray.End
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor

/-! # Categorical Morita equivalence inside a connected component

For `X` a 2-condensate of `G`, postcomposition identifies `End(X)`
with module endofunctors on `Hom(G,X)`. Reversing the tensor products
accounts for the order of composition in EGNO Definition 7.12.17.
In particular, the loop categories at any linked simple objects are
categorically Morita equivalent. No global generation or completeness
assumption is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory MonoidalOpposite
attribute [local instance] Comparison.action
set_option backward.isDefEq.respectTransparency false
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] {G X : B} (k : Type*) [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B]

/-- The equivalence sends a loop `f` to `m ↦ m ≫ f`. -/
def Condensation.endEquivalence (c : Condensation G X) :
    EndMonoidal X ≌ EndMonoidal (Comparison.obj G k X) := by
  letI : (Gray.onEnd (Comparison.pseudofunctor G k) X).IsEquivalence := c.onHom k X
  exact (Gray.onEnd (Comparison.pseudofunctor G k) X).asEquivalence

instance (c : Condensation G X) : (c.endEquivalence k).functor.Monoidal :=
  inferInstanceAs (Gray.onEnd (Comparison.pseudofunctor G k) X).Monoidal

instance (c : Condensation G X) : (c.endEquivalence k).functor.Linear k :=
  inferInstanceAs ((Comparison.onHom G k X X).Linear k)

/-- The exact module witnessing the duality is the hom category itself,
acted on by precomposition at the source. -/
def Condensation.moritaDual (c : Condensation G X) :
    MoritaDualEquivalence (C := EndMonoidal G) (D := EndMonoidal X) k (G ⟶ X) where
  equiv := reversedEquivalence (c.endEquivalence k)
  monoidal := inferInstanceAs (reversedEquivalence (c.endEquivalence k)).functor.Monoidal
  linear r f g m := by
    change m ◁ (r • f + g) = r • (m ◁ f) + m ◁ g
    rw [LocallyAdditive.whiskerLeft_add, LocallyLinear.whiskerLeft_smul]

include k in
omit [HasAdjoints B] in
/-- Every object is projective in the semisimple category `Hom(G,X)`. -/
theorem Comparison.exactAction (G X : B) : IsExactModuleAction (EndMonoidal G) (G ⟶ X) :=
  fun _ _ _ => projective_of_semisimple
    (fun m : G ⟶ X => LocallyFiniteSemisimple.semisimple (k := k) m) _

/-- A single 2-condensation realizes the categorical Morita criterion
on the hom category. For fusion loop categories this gives a Morita
equivalence in the usual sense. -/
theorem Condensation.morita (c : Condensation G X) :
    AreCategoricallyMoritaEquivalent.{v,w} k (EndMonoidal G) (EndMonoidal X) :=
  ⟨G ⟶ X, inferInstance, inferInstance, inferInstance, Comparison.action G X,
    Comparison.linearAction G k X, Comparison.exactAction k G X, ⟨c.moritaDual k⟩⟩

/-- Loop categories at linked simple objects are Morita equivalent.
Only the target needs to be simple for this direction of the criterion. -/
theorem Linked.morita [SimpleObject X] (h : Linked G X) :
    AreCategoricallyMoritaEquivalent.{v,w} k (EndMonoidal G) (EndMonoidal X) :=
  (h.condenses k).some.morita k

end CatLib.TwoCategory
