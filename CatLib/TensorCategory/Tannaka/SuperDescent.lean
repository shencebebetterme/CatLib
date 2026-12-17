/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:08:01 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedDescent

/-! # Uniqueness of super fiber functors by descent (EGNO 9.11.4–5)

The mixed algebras in both directions are nontrivial by exactness and
faithfulness. The super interchange law supplies the signed coefficients.
Character descent therefore applies without any finiteness assumption
on the number of tensor generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.IsSuperFiberFunctor
open CategoryTheory Limits MatrixCoefficient
open scoped MatrixCoefficient.Mixed
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

universe u
variable {k : Type u} [Field k] [NeZero (2 : k)] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [EssentiallySmall.{u} C]
  {F G : C ⥤ ModuleCat.{u} k} [F.Monoidal] [G.Monoidal]
  {z : TensorAut F} {t : TensorAut G}

/-- Two super fiber functors on an essentially small source are evenly
tensor isomorphic. No semisimplicity or growth hypothesis is needed. -/
theorem exists_evenIso_of_essentiallySmall
    (hF : IsSuperFiberFunctor F z) (hG : IsSuperFiberFunctor G t) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
      z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X := by
  let := hF.linear
  let := hG.linear
  let := hF.faithful
  let := hG.faithful
  let := hF.preservesFiniteLimits
  let := hG.preservesFiniteLimits
  let := hF.preservesFiniteColimits
  let := hG.preservesFiniteColimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : G.Additive := Functor.additive_of_preserves_binary_products _
  let := hF.finite
  let := hG.finite
  let := hasMixedColimit F G
  let := hasMixedColimit G F
  let := Mixed.nontrivial F G
  let := Mixed.nontrivial G F
  obtain ⟨χ⟩ := Mixed.exists_character F G ((Mixed.coefficients F G).signed hF hG)
    ((Mixed.coefficients G F).signed hG hF)
  exact Mixed.exists_evenIso hF hG χ

end CatLib.Tannaka.IsSuperFiberFunctor
