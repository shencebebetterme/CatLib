/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:42:06 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedCharacters
public import CatLib.TensorCategory.Tannaka.MixedGeneration

/-! # Uniqueness for finitely tensor-generated sources (EGNO 9.11.5)

For a finite set of tensor generators, the signed mixed coend has a
nonzero commutative quotient of finite type. An algebraically closed
field therefore supplies an even isomorphism. No projectives, lifted
parities or semisimplicity are assumed.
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

/-- Deligne's uniqueness statement for every tensor category generated
by a finite family under tensor products, finite sums and subquotients. -/
theorem exists_evenIso_of_tensorGenerated {P : ObjectProperty C} [Finite {X // P X}]
    (hF : IsSuperFiberFunctor F z) (hG : IsSuperFiberFunctor G t) (hP : TensorGeneratedBy P) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
      z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X := by
  let := hF.linear
  let := hG.linear
  let := hG.faithful
  let := hF.preservesFiniteLimits
  let := hG.preservesFiniteLimits
  let := hF.preservesFiniteColimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : G.Additive := Functor.additive_of_preserves_binary_products _
  let := hF.finite
  let := hG.finite
  let := hasMixedColimit F G
  let := Mixed.nontrivial F G
  let := Mixed.finiteType_of_tensorGenerated F G hP
  obtain ⟨χ⟩ := ((Mixed.coefficients F G).signed hF hG).exists_character (k := k)
  exact Mixed.exists_evenIso hF hG χ

end CatLib.Tannaka.IsSuperFiberFunctor
