/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:09:10 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedGeneric
public import CatLib.TensorCategory.Tannaka.MixedParityOver

/-! # Generic comparison over two independent copies of a field

For super fiber functors valued in an extension of an algebraically
closed field, there are two embeddings of the extension into a common
field such that their scalar extensions are evenly tensor isomorphic.
The embeddings are linearly disjoint over the original field. In
particular this applies to independent copies of one functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.IsSuperFiberFunctorOver

open CategoryTheory Limits MonoidalCategory MatrixCoefficient
open scoped MatrixCoefficient.Mixed TensorProduct
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type*} [Field k] [IsAlgClosed k] {K : Type u} [Field K]
    [Algebra k K] [NeZero (2 : K)]
    {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [Linear k C] [LocallyFinite k C] [Simple (𝟙_ C)]
    [EssentiallySmall.{u} C] {F G : C ⥤ ModuleCat.{u} K} [F.Monoidal] [G.Monoidal]
    {z : TensorAut F} {t : TensorAut G}

/-- Generic even comparison of super fiber functors over an extension. -/
theorem exists_evenIso_independent (hF : IsSuperFiberFunctorOver k F z)
    (hG : IsSuperFiberFunctorOver k G t) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (σ τ : K →ₐ[k] Ω),
      Function.Injective (Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _)) ∧
      ∃ e : F ⋙ ModuleCat.extendScalars σ.toRingHom ≅ G ⋙ ModuleCat.extendScalars τ.toRingHom,
        e.hom.IsMonoidal ∧ ∀ X,
          (ModuleCat.extendScalars σ.toRingHom).map (z.asIso.hom.hom.app X) ≫ e.hom.app X =
          e.hom.app X ≫ (ModuleCat.extendScalars τ.toRingHom).map (t.asIso.hom.hom.app X) := by
  let := hF.linear
  let := hG.linear
  let := hF.preservesFiniteLimits
  let := hG.preservesFiniteLimits
  let := hG.preservesFiniteColimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : G.Additive := Functor.additive_of_preserves_binary_products _
  let := hG.finite
  let := hasMixedColimit F G
  obtain ⟨Ω,field,χ,inj⟩ := Mixed.generic_character F G k hF hG
  let := ((Mixed.rightField F G χ).comp (algebraMap k K)).toAlgebra
  let σ : K →ₐ[k] Ω := { Mixed.leftField F G χ with
    commutes' := fun a => congrArg χ (Mixed.source_ground F G k a) }
  let τ : K →ₐ[k] Ω := { Mixed.rightField F G χ with commutes' := fun _ => rfl }
  refine ⟨Ω,field,inferInstance,σ,τ,?_,Mixed.exists_evenIso_over χ hF hG⟩
  have e : (Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _)).toRingHom =
      χ.comp (Mixed.scalarPair F G k) := by
    apply RingHom.ext
    intro v
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => rw [map_add,map_add,hv,hw]
    | tmul a b =>
      change χ (Mixed.source F G a) * χ (algebraMap K _ b) = χ (Mixed.scalarPair F G k _)
      rw [← map_mul]
      rfl
  exact show Function.Injective (Algebra.TensorProduct.lift σ τ
    (fun _ _ => Commute.all _ _)).toRingHom from e.symm ▸ inj

end CatLib.Tannaka.IsSuperFiberFunctorOver
