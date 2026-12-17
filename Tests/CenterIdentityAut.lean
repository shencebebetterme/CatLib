/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:11:16 +08:00
-/
import CatLib.FusionCategory.Center.IdentityAutCenter
import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Computing and transporting the monodromy isomorphism -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TensorIdentityAut CatLib.FusionCenter
namespace TestCenterIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

example (X : C) (hx : IsTensorInvertible X) (Y : C) :
    X ◁ (ofInvertible hx).app Y = (β_ X Y).hom ≫ (β_ Y X).hom :=
  ofInvertible_spec hx Y

example (X Y : C) (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y) :
    ofInvertible (hx.tensor hy) = ofInvertible hx * ofInvertible hy :=
  ofInvertible_tensor hx hy

example (s t : TensorIdentityAut C) (e : s.centralUnit ≅ t.centralUnit) : s = t :=
  centralUnit_iso_iff.mp ⟨e⟩

end

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

section
variable {C : Type*} [Category* C] [BraidedFusionCategory k C] (nd : IsMugerNondegenerate C)

include k nd in
example (s : TensorIdentityAut C) : ∃! u : (Skeleton C)ˣ, monodromyHom C u = s := by
  obtain ⟨u, h⟩ := (monodromyEquiv k nd).surjective s
  exact ⟨u, h, fun v hv => (monodromyEquiv k nd).injective (hv.trans h.symm)⟩

example (e : LinearBraidedEquivalence k C C) (u : (Skeleton C)ˣ) :
    monodromyEquiv k nd (Units.mapEquiv (Skeleton.mulEquiv e.equiv) u) =
      transport e.equiv (monodromyEquiv k nd u) :=
  (monodromyEquiv_natural k nd nd e.equiv u).symm

end

section
variable {C : Type*} [Category* C] [FusionCategory k C]

example (s : TensorIdentityAut (Center C)) :
    ∃ u : (Skeleton (Center C))ˣ, centerMonodromyEquiv k C u = s :=
  (centerMonodromyEquiv k C).surjective s

example (X Y : Center C) (hx : IsTensorInvertible X) :
    X.1 ◁ ((centerMonodromyEquiv k C ((isTensorInvertible_iff_isUnit X).mp hx).unit).app Y).f =
      (X.2.β Y.1).hom ≫ (Y.2.β X.1).hom :=
  centerMonodromyEquiv_spec k hx Y

end

#print axioms TensorIdentityAut.monodromyHom
#print axioms TensorIdentityAut.monodromyHom_eq_one_iff
#print axioms TensorIdentityAut.monodromyHom_surjective_of_fusion
#print axioms TensorIdentityAut.monodromyEquiv
#print axioms TensorIdentityAut.monodromyEquiv_spec
#print axioms TensorIdentityAut.monodromyEquiv_natural
#print axioms FusionCenter.centerMonodromyEquiv
#print axioms FusionCenter.centerMonodromyEquiv_spec
#print axioms FusionCenter.centerMonodromyEquiv_natural

end TestCenterIdentityAut
