/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:50:04 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.DualPairing
public import CatLib.TensorCategory.Reconstruction.Quasi.DualTensor
public import CatLib.TensorCategory.Reconstruction.Quasi.UniquenessDimension

/-! # The dual identification and the quasi-antipode (EGNO §5.13)

EGNO 5.12.8 supplies the identification ξ. In the presence of the other
duals, all components of an endomorphism can be recovered from its action on
dual objects. In finite dimension this also gives surjectivity of the antipode.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (F : C ⥤ ModuleCat.{w} k)

/-- The choice of ξ on p. 112. Finiteness enters through EGNO 5.12.8. -/
def quasiDualIso [Abelian C] [Linear k C] [MonoidalPreadditive C] [RingCategory k C]
    [FiniteAbelianCategory k C] (J : QuasiFiberStructure k F) : F ≅ quasiDual k F :=
  (J.nonempty_iso (quasiDualStructure k F J)).some

variable [LeftRigidCategory C] (ξ : F ≅ quasiDual k F)

/-- The transpose of an endomorphism detects it on all objects in a rigid category. -/
theorem quasiAntipode_injective : Function.Injective (quasiAntipode k F ξ) := by
  intro a b h
  have hd : quasiDualEnd k F a = quasiDualEnd k F b :=
    (AlgEquiv.op (endAlgEquivOfIso k ξ.symm)).injective h
  have hv (X : C) : a.asHom.app (Xᘁ) = b.asHom.app (Xᘁ) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    apply Module.eval_apply_injective k
    refine LinearMap.ext fun φ => ?_
    exact congrArg (fun t : (End (quasiDual k F))ᵐᵒᵖ =>
      (show Module.Dual k (F.obj (Xᘁ)) from (t.unop.asHom.app X).hom φ) x) hd
  refine End.ext (NatTrans.ext (funext fun Y => ?_))
  let e := rightDualIso (LeftRigidCategory.leftDual Y).exact
    (RightRigidCategory.rightDual (ᘁY : C)).exact
  apply (cancel_mono (F.map e.hom)).mp
  rw [← a.asHom.naturality, ← b.asHom.naturality, hv]

/-- In finite dimension the unital antihomomorphism in §5.13 is bijective
as soon as C has duals of both handedness. -/
theorem quasiAntipode_bijective [FiniteDimensional k (End F)] :
    Function.Bijective (quasiAntipode k F ξ) := by
  let u : (End F)ᵐᵒᵖ ≃ₗ[k] End F := (MulOpposite.opLinearEquiv k).symm
  let S := u.toLinearMap.comp (quasiAntipode k F ξ).toLinearMap
  have hi : Function.Injective S := u.injective.comp (quasiAntipode_injective k F ξ)
  have hs := LinearMap.injective_iff_surjective.mp hi
  exact ⟨quasiAntipode_injective k F ξ, fun y => by
    obtain ⟨x, hx⟩ := hs (u y)
    exact ⟨x, u.injective hx⟩⟩

end CatLib.FiberEnd
