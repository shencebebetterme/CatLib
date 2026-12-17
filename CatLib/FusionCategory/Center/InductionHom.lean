/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:43:33 +08:00
-/
module

public import CatLib.FusionCategory.Center.GrassmannianAction
public import CatLib.Models.GradedVec.Twist.TensorAutomorphisms

/-! # Induction as a group homomorphism and its exact kernel -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] centerRigid

def inductionHom (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [FusionCategory k C] : TensorAutEquivClass k C →* BraidedAutEquivClass k (Center C) :=
  MonoidHom.mk' (Quotient.lift (fun F : LinearTensorAutoequivalence k C => induce k F.functor)
    (fun F H (h : MonoidallyIsomorphic F.functor H.functor) =>
      (induce_eq_iff k _ _).mpr (h.whiskerLeft _))) (by
        intro a b
        exact Quotient.inductionOn₂ a b fun F H => induce_comp k H.functor F.functor)

namespace TwistedGradedVec
attribute [local instance] fusionCategory_center FusionCategory.center braidedFusionCenter
open ScalarCocycle
variable {G : Type} [Group G] [Fintype G]
local notation "V" => Untwisted ℂ G
local notation "π₂" => classes G ℂˣ
local notation "D" => inductionHom ℂ (Untwisted ℂ G)

theorem inductionHom_apply (p : MulAut G) (j : scalarCocycles G ℂˣ) :
    (D) (tensorAutEquiv G ⟨π₂ j,p⟩) = inductionClass p⁻¹ j :=
  congrArg (D) (realizeAut_apply p j)

theorem inductionHom_ker :
    ((D).comp (tensorAutEquiv G).toMonoidHom).ker =
      (MulAut.conj (G := G)).range.map (SemidirectProduct.inr (φ := action G ℂˣ)) := by
  ext ⟨c,p⟩
  obtain ⟨j,rfl⟩ := classes_surjective c
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    inductionHom_apply,inductionClass_eq_one_iff,← outer_eq_one,map_inv,inv_eq_one,
    outer,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨h,hj⟩
    exact ⟨p,h,by rw [hj]; rfl⟩
  · rintro ⟨q,h,eq⟩
    have r : q = p := congrArg SemidirectProduct.right eq
    exact ⟨r ▸ h,congrArg SemidirectProduct.left eq.symm⟩

theorem inductionHom_range :
    (D).range = MulAction.stabilizer (BraidedAutEquivClass ℂ (Center (V))) (canonicalCopy G).val := by
  ext a
  rw [mem_stabilizer_iff_induced]
  constructor
  · rintro ⟨b,rfl⟩
    exact Quotient.inductionOn b fun F => ⟨F.functor,F.monoidal,F.equivalence,F.additive,F.linear,rfl⟩
  · rintro ⟨P,m,e,d,l,rfl⟩
    exact ⟨TensorAutEquivClass.of ⟨P⟩,rfl⟩

end TwistedGradedVec
end CatLib
