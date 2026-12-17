/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:50:48 +08:00
-/
module

public import CatLib.TensorCategory.Module.DelignePairing
public import CatLib.TensorCategory.Distinguished.UnimodularMultitensor
public import CatLib.CategoryTheory.Abelian.GeneratorPairing
public import CatLib.CategoryTheory.Abelian.DeligneGenerator
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator

/-! # Unimodularity of the enveloping tensor product

The projective generator of the exterior product is the exterior square of
a projective generator. Its pairing extends uniquely to all projectives
and identifies the Nakayama object at the unit with the unit again.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory Limits

universe u v w l
variable {k : Type l} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k E]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C C E)
  (unit : 𝟙_ E ≅ T.tensor.obj.obj (𝟙_ C, 𝟙_ C))

include T unit in
/-- The tensor product of the two dualities at the unit gives the
corresponding duality in the enveloping category. -/
theorem isUnimodular (h : IsUnimodularMultitensorCategory k C) :
    IsUnimodularMultitensorCategory k E := by
  obtain ⟨t⟩ := h
  obtain ⟨G, pG, sG⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  let β := T.exteriorForm t G
  let hβ := T.exteriorForm_natural t G
  let gen := T.projective_identity_sum G G sG sG
  let b (P : E) [Projective P] := GeneratorPairing.extend β hβ gen P
  refine ⟨⟨fun P _ => Linear.homCongr k (Iso.refl P) unit ≪≫ₗ b P ≪≫ₗ
    (Linear.homCongr k unit (Iso.refl P)).dualMap, ?_⟩⟩
  intro P R _ _ f g a
  change b P ((𝟙 _ ≫ (f ≫ g)) ≫ unit.hom) ((unit.inv ≫ a) ≫ 𝟙 _) =
    b R ((𝟙 _ ≫ g) ≫ unit.hom) ((unit.inv ≫ (a ≫ f)) ≫ 𝟙 _)
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  exact (GeneratorPairing.extend_natural β hβ gen f (g ≫ unit.hom) (unit.inv ≫ a)).trans
    (by rw [Category.assoc])

end CatLib.DeligneTensorProduct
