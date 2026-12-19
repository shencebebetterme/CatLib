/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:19:31 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.MarkedOrbit
public import CatLib.TensorCategory.Module.ExtensionSquare
public import CatLib.TensorCategory.Factorization.Orbit

/-! # Detecting a factorization through two presentations of the same category -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open MixedRankOne.ExteriorAction Functor.LaxLeftLinear Functor.LeftLinear
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {C : Type*} [Category.{v} C]
    [FiniteTensorCategory k C]
variable {D E Q U : Type*}
    [Category.{v} D] [Category.{v} E] [Category.{v} Q] [Category.{v} U]
    [FiniteTensorCategory k D] [FiniteTensorCategory k E] [FiniteTensorCategory k Q]
    [Abelian U] [Linear k U]
    (S : DeligneTensorProduct.{v,max (v+1) l} k Q C U)


    (c : DualModel k C C D)
    (j : D ⥤ E) [j.Monoidal] [j.Additive] [IsTensorFunctor k j] [j.Full]
    (q : Q ⥤ E) [q.Monoidal]

/-- It suffices to compare the two embeddings after a change of model.
On the second factor alone the comparison is natural. On products an
objectwise isomorphism suffices. -/
theorem marked_product {V : Type*} [Category* V] [Preadditive V] [Linear k V]
    (f : U ≌ V) [f.functor.Linear k] (g : E ≌ V) [g.functor.Linear k]
    (u : q ⋙ g.functor ≅ (Prod.sectL Q (𝟙_ C) ⋙ S.tensor.obj) ⋙ f.functor)
    (v : ∀ X Y, Nonempty (g.functor.obj (j.obj X ⊗ q.obj Y) ≅
      f.functor.obj (S.tensor.obj.obj (Y,c.base.functor.obj X)))) :
    ∃ (_ : q.Additive) (_ : IsTensorFunctor k q) (_ : q.Full),
      FiniteFactorization.Exact (k := k) j q := by
  let := RingCategory.simpleUnit (C := C) k
  let := c.base_linear
  let e := g.trans f.symm
  let : f.inverse.Linear k := CategoryTheory.Equivalence.inverseLinear k f
  let : e.functor.Linear k := (inferInstance : (g.functor ⋙ f.inverse).Linear k)
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)
  let W := Prod.sectL Q (𝟙_ C) ⋙ S.tensor.obj
  let : W.Full := (exterior_embedding S (𝟙_ C)).full
  let : W.Linear k := (S.tensor.property.1 _).2
  let : PreservesFiniteColimits W := (S.tensor.property.1 _).1
  let w : q ⋙ e.functor ≅ W := Functor.isoWhiskerRight u f.inverse ≪≫
    Functor.isoWhiskerLeft W f.unitIso.symm
  obtain ⟨qa,qt,qf⟩ := tensor_of_evaluation (k := k) q e.functor W w
  refine ⟨qa,qt,qf,?_⟩
  let a : Q ≌ Q := CategoryTheory.Equivalence.refl
  let b : D ≌ D := CategoryTheory.Equivalence.refl
  let : a.functor.Linear k := inferInstanceAs ((𝟭 Q).Linear k)
  let : b.functor.Linear k := inferInstanceAs ((𝟭 D).Linear k)
  let P := S.swap.ofEquivalences c.base a
  let H := (deligneRestriction k E P.tensor).obj
    ⟨e.inverse,inferInstanceAs (PreservesFiniteColimits e.inverse),inferInstance⟩
  let T := P.ofSquare b a e.symm H (Iso.refl _)
  apply FiniteFactorization.exact_of_product T
  intro X Y
  let r : e.functor.obj (j.obj X ⊗ q.obj Y) ≅ S.tensor.obj.obj (Y,c.base.functor.obj X) :=
    f.inverse.mapIso (v X Y).some ≪≫ f.unitIso.symm.app _
  exact ⟨e.inverse.mapIso r.symm ≪≫ e.unitIso.symm.app _⟩

end CatLib.RelativeSequence
