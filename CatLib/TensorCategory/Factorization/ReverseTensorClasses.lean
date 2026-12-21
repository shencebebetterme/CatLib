/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:34:54 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseTensor

/-! # Reversing tensor order on marked factorization classes -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped Classical
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
universe v
attribute [local instance] Abelian.hasFiniteBiproducts FiniteTensorCategory.reverseTensor

variable {k : Type v} [Field k] [IsAlgClosed k] {C A : Type*} [Category.{v} A] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]

open Functor.LaxMonoidal
namespace Diagram

theorem Equivalent.swapTensor {X Y : Diagram k Cᴹᵒᵖ A} (h : X.Equivalent Y) :
    X.swapTensor.Equivalent Y.swapTensor := by
  obtain ⟨H,hm,hl,he,a,b,ha,hb⟩ := h
  let : (reversedFunctor H).IsEquivalence :=
    inferInstanceAs (reversedEquivalence H.asEquivalence).functor.IsEquivalence
  let : (reversedFunctor H).Linear k := by unfold reversedFunctor; infer_instance
  let u : X.swapTensor.first ⋙ reversedFunctor H ≅ Y.swapTensor.first :=
    NatIso.ofComponents (fun c => (b.app (mop c)).mop)
      (fun f => congrArg Quiver.Hom.mop (b.hom.naturality f.mop))
  let w : X.swapTensor.second ⋙ reversedFunctor H ≅ Y.swapTensor.second :=
    NatIso.ofComponents (fun x => (a.app x.unmop).mop)
      (fun f => congrArg Quiver.Hom.mop (a.hom.naturality f.unmop))
  let mon : (reversedFunctor H).Monoidal := inferInstance
  refine ⟨reversedFunctor H,mon,(inferInstance : (reversedFunctor H).Linear k),
    (inferInstance : (reversedFunctor H).IsEquivalence),u,w,?_,?_⟩
  · constructor
    · exact congrArg Quiver.Hom.mop hb.unit
    · intro c d
      exact congrArg Quiver.Hom.mop (hb.tensor (mop d) (mop c))
  · constructor
    · exact congrArg Quiver.Hom.mop ha.unit
    · intro x y
      exact congrArg Quiver.Hom.mop (ha.tensor y.unmop x.unmop)

theorem swapTensor_twice (X : Diagram k Cᴹᵒᵖ A) :
    X.swapTensor.swapTensor.Equivalent X := by
  let H := (mopMopEquivalence X.middle).functor
  let : H.Linear k := ⟨fun _ _ => rfl⟩
  let u : X.swapTensor.swapTensor.first ⋙ H ≅ X.first := Iso.refl _
  let w : X.swapTensor.swapTensor.second ⋙ H ≅ X.second := Iso.refl _
  let mon : H.Monoidal := inferInstanceAs (mopMopEquivalence X.middle).functor.Monoidal
  refine ⟨H,mon,(inferInstance : H.Linear k),(inferInstance : H.IsEquivalence),u,w,?_,?_⟩
  · constructor
    · simp only [u,Iso.refl_hom,NatTrans.id_app,Category.comp_id]
      exact Category.id_comp (ε X.first)
    · intro x y
      simp only [u,Iso.refl_hom,NatTrans.id_app,Category.comp_id,id_tensorHom_id,Category.id_comp]
      exact Category.id_comp (μ X.first x y)
  · constructor
    · simp only [w,Iso.refl_hom,NatTrans.id_app,Category.comp_id]
      exact Category.id_comp (ε X.second)
    · intro x y
      simp only [w,Iso.refl_hom,NatTrans.id_app,Category.comp_id,id_tensorHom_id,Category.id_comp]
      exact Category.id_comp (μ X.second x y)

end Diagram

/-- Simultaneously exchange the factors and reverse tensor order.
The double reversal fixes both embeddings monoidally. -/
def swapTensorEquiv : ExFac k Cᴹᵒᵖ A ≃ ExFac k Aᴹᵒᵖ C where
  toFun := Quot.map Diagram.swapTensor (fun _ _ h => h.swapTensor)
  invFun := Quot.map Diagram.swapTensor (fun _ _ h => h.swapTensor)
  left_inv := by rintro ⟨x⟩; exact Quot.sound x.swapTensor_twice
  right_inv := by rintro ⟨x⟩; exact Quot.sound x.swapTensor_twice

end CatLib.FiniteFactorization
