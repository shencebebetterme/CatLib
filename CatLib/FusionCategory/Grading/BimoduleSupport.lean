/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:30:38 +08:00
-/
module

public import CatLib.FusionCategory.GradedComponents
public import CatLib.FusionCategory.Dimension.Epimorphism
public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.TensorCategory.Module.BimodulePresentation

/-! # Homogeneous bimodules over algebras in the neutral component

The balanced tensor product is an epimorphic image of the ambient tensor
product. Thus it multiplies degrees in their original order. Conversely,
the free A–B bimodule on a homogeneous object has the same degree if both
algebras are neutral. These are ingredients of EGNO Lemma 9.8.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k C G : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] [Group G] (γ : FusionGrading k C G)

/-- Relative tensor products multiply homogeneous carrier degrees, even
when the intermediate algebra itself has no specified degree. -/
theorem tensorBimod_support {A B D : Mon C} (P : Bimod A B) (Q : Bimod B D)
    {g h : G} (hp : γ.component k C g P.X) (hq : γ.component k C h Q.X) :
    γ.component k C (g*h) (P.tensorBimod Q).X := by
  apply (γ.component k C (g*h)).prop_of_epi
    (coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X B.X Q.X).hom ≫ P.X ◁ Q.actLeft))
  exact γ.tensor_support hp hq

variable (A B : Mon C)

/-- The free bimodule on X, first adjoining the right action and then
the commuting left action. Its carrier is A ⊗ (X ⊗ B). -/
def freeCarrierBimodule (X : C) : Bimod A B :=
  (Bimodule.fromActionModules A B).obj
    ((leftActionMonad (RightModules B.X) A.X).free.obj ((rightModuleMonad B.X).free.obj X))

/-- All supported degrees in C occur as degrees of nonzero bimodules over
nonzero neutral algebras. No commutativity or separability is required. -/
theorem exists_bimodule_in_degree
    (ha : γ.component k C 1 A.X) (hb : γ.component k C 1 B.X)
    (na : ¬ IsZero A.X) (nb : ¬ IsZero B.X) {g : G} (hit : ∃ i, γ.degree i = g) :
    ∃ M : Bimod A B, γ.component k C g M.X ∧ ¬ IsZero M.X := by
  obtain ⟨i,hi⟩ := hit
  let M := freeCarrierBimodule A B i.rep
  refine ⟨M, ?_, ?_⟩
  · change γ.component k C g (A.X ⊗ (i.rep ⊗ B.X))
    simpa using γ.tensor_support ha (γ.tensor_support ((γ.component_simple_rep g i).mpr hi) hb)
  · intro z
    change IsZero (A.X ⊗ (i.rep ⊗ B.X)) at z
    have e := fusionFPDim_of_isZero k z
    rw [fusionFPDim_tensor, fusionFPDim_tensor] at e
    exact (mul_pos (fusionFPDim_pos_of_nonzero k _ na)
      (mul_pos (fusionFPDim_rep_pos k i) (fusionFPDim_pos_of_nonzero k _ nb))).ne' e

end CatLib.FusionGrading
