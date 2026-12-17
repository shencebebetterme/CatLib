/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:19:22 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Basic
public import CatLib.TwoCategory.TwoVect.Adjoints
public import CatLib.TensorCategory.Module.RegularBimoduleCenter
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # A bimodule section of the multiplication counit

The separability condition of Décoppet, arXiv:2205.06453 Definition 2.1.7, asks for
a section in bimodule transformations. Here the input consists of a
right adjoint to the actual multiplication, the bimodule structure on
the resulting endofunctor and a bimodule lift of its counit. We prove
the existence of a bimodule section under projectivity of the central
unit. This does not yet construct the bimodule adjoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory MonoidalOpposite

section Regular
variable (C : Type*) [Category* C] [MonoidalCategory C]
local notation "B" => BimoduleFunctor C C C C

/-- The center equivalence sends the central unit to the identity of the
regular bimodule. Thus projectivity of the former implies that of the latter. -/
theorem regularIdentity_projective [Projective (𝟙_ (Center C))] :
    Projective (BimoduleFunctor.id C C C) := by
  let E := BimoduleFunctor.regularCenterEquivalence C
  have hp := (E.map_projective_iff (𝟙_ (Center C))).mpr inferInstance
  have h := Projective.of_iso (Functor.Monoidal.εIso E.functor).symm hp
  exact ((mopEquiv B).map_projective_iff (BimoduleFunctor.id C C C)).mp h

variable {C}

/-- The forgetful functor reflects epimorphisms, since bimodule
transformations are determined by their underlying natural maps. -/
theorem bimodule_epi_of_epi {F G : BimoduleFunctor C C C C}
    (ε : F ⟶ G) [Epi ε.hom] : Epi ε := by
  constructor
  intro T a b h
  apply BimoduleFunctor.Hom.ext
  exact (cancel_epi ε.hom).mp (congrArg BimoduleFunctor.Hom.hom h)

/-- Split an epic bimodule transformation onto the identity. The lift
is a natural map satisfying both the left and the right action squares. -/
theorem bimodule_section [Projective (𝟙_ (Center C))]
    {F : BimoduleFunctor C C C C} (ε : F ⟶ BimoduleFunctor.id C C C) [Epi ε.hom] :
    ∃ s : BimoduleFunctor.id C C C ⟶ F, s ≫ ε = 𝟙 _ := by
  let := regularIdentity_projective C
  let := bimodule_epi_of_epi ε
  exact Projective.factors (𝟙 _) ε

end Regular

universe u
variable {k : Type u} [Field k] [IsAlgClosed k]

namespace AlgebraObject
variable (A : AlgebraObject k)
  {R : A.base ⟶ TwoVect.tensor A.base A.base}
  (adj : A.algebra.mul.obj ⊣ R.obj)

include adj in
/-- The right adjoint of the multiplication is faithful. Every object
is the multiplication of an exterior pair up to the left unitor. -/
theorem mulRight_faithful : R.obj.Faithful := by
  constructor
  intro x y f g eq
  let p := (deligne A.base A.base).tensor.obj.obj (onLine A.algebra.unit, x)
  let i : A.algebra.mul.obj.obj p ≅ x := A.algebra.coherence.leftUnitor x
  apply (cancel_epi i.hom).mp
  apply (adj.homEquiv p y).injective
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right, eq]

/-- The ordinary adjunction is available without rigidity. Use the same
right adjoint 1-cell as the bicategory and recover its functor adjunction. -/
def mulAdjunction : A.algebra.mul.obj ⊣ (rightAdjointData A.algebra.mul).1.obj := by
  letI : Limits.PreservesFiniteColimits A.algebra.mul.obj := A.algebra.mul.property.1
  letI : A.algebra.mul.obj.IsLeftAdjoint :=
    FiniteRightAdjoint.isLeftAdjoint k A.algebra.mul.obj
  exact Adjunction.ofIsLeftAdjoint A.algebra.mul.obj

/-- The right adjoint 1-cell of multiplication is faithful. -/
theorem rightAdjoint_faithful : (rightAdjointData A.algebra.mul).1.obj.Faithful :=
  A.mulRight_faithful A.mulAdjunction

local notation "D" => A.toMonoidal.base.carrier

/-- For any bimodule lift of the multiplication counit `m ∘ R ⟶ Id`,
projectivity of the central unit yields an actual bimodule section
`s ≫ ε = 𝟙`. The lift can use any isomorphic presentation of the composite. -/
theorem mulCounit_section [Projective (𝟙_ (Center D))]
    (F : BimoduleFunctor D D D D) (i : F.toFunctor ≅ R.obj ⋙ A.algebra.mul.obj)
    (ε : F ⟶ BimoduleFunctor.id D D D) (w : ε.hom = i.hom ≫ adj.counit) :
    ∃ s : BimoduleFunctor.id D D D ⟶ F, s ≫ ε = 𝟙 _ := by
  let hf := A.mulRight_faithful adj
  have he : Epi adj.counit := NatTrans.epi_of_epi_app _
  have : Epi ε.hom := by
    rw [w]
    exact @epi_comp _ _ _ _ _ i.hom (by infer_instance) adj.counit he
  exact bimodule_section ε

/-- Semisimplicity of the Drinfeld center suffices to split every such
counit as a bimodule transformation. -/
theorem mulCounit_section_of_semisimple [Abelian (Center D)]
    (ss : ∀ z : Center D, IsFiniteSemisimple z)
    (F : BimoduleFunctor D D D D) (i : F.toFunctor ≅ R.obj ⋙ A.algebra.mul.obj)
    (ε : F ⟶ BimoduleFunctor.id D D D) (w : ε.hom = i.hom ≫ adj.counit) :
    ∃ s : BimoduleFunctor.id D D D ⟶ F, s ≫ ε = 𝟙 _ := by
  let := projective_of_semisimple ss (𝟙_ (Center D))
  exact A.mulCounit_section adj F i ε w

end AlgebraObject
end CatLib.TwoCategory.TwoVect
