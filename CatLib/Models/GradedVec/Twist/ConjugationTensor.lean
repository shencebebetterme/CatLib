/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:29:14 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ConjugationReconstruction

/-! # Tensor products of projective conjugation actions

The two outer associators in the center tensor product contribute
ω(a,b,x) and ω(x,aˣ,bˣ). The middle inverse associator contributes
ω(a,x,bˣ)⁻¹. Together they give the coproduct coefficient γ_x(a,b).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GradedVec
universe u
variable {k G : Type u} [Field k] [Group G]
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive

/-- On u_a ⊗ (v_b ⊗ w_c), rebracketing to the left multiplies by ω(a,b,c)⁻¹. -/
theorem GradedVec.twistAssociator_inv_pureTensor (ω : G → G → G → kˣ)
    (X Y Z : Discrete G ⥤ ModuleCat.{u} k) {a b c bc g : G} (p : b*c=bc) (q : a*bc=g)
    (u : X.obj ⟨a⟩) (v : Y.obj ⟨b⟩) (w : Z.obj ⟨c⟩) :
    (twistAssociator ω X Y Z).inv.app ⟨g⟩ (pureTensor X (Y ⊗ Z) q u (pureTensor Y Z p v w)) =
      ((ω a b c)⁻¹ : kˣ).val • pureTensor (X ⊗ Y) Z (by rw [mul_assoc,p,q])
        (pureTensor X Y rfl u v) w := by
  subst bc
  let e := ((twistAssociator ω X Y Z).app ⟨g⟩).toLinearEquiv
  apply e.injective
  change e (e.symm _) = (twistAssociator ω X Y Z).hom.app _ _
  rw [LinearEquiv.apply_symm_apply, map_smul, twistAssociator_hom_pureTensor, smul_smul,
    ← Units.val_mul,inv_mul_cancel, Units.val_one, one_smul]

namespace TwistedGradedVec
variable {ω : G → G → G → kˣ} {h : IsAssociatorCocycle ω}
  (S T : Center (TwistedGradedVec ω h))
local notation "V" => ObjectProperty.FullSubcategory.obj (Sigma.fst S)
local notation "W" => ObjectProperty.FullSubcategory.obj (Sigma.fst T)
local notation "L" => GradedVec.line k

open ConjugationAction in
/-- The action on the tensor product is the γ-weighted diagonal action. This
computes the transport of the actual center tensor product on every pure tensor. -/
theorem centralTransport_tensor {a b c d : G} (x : G) (p : a*x=x*c) (q : b*x=x*d)
    (t : (a*b)*x=x*(c*d)) (v : (V).obj ⟨a⟩) (w : (W).obj ⟨b⟩) :
    centralTransport (S ⊗ T) x t (pureTensor V W rfl v w) =
      ((conjugationCochain ω x a b : kˣ) : k) • pureTensor V W rfl
        (centralTransport S x p v) (centralTransport T x q w) := by
  let X : TwistedGradedVec ω h := L x
  let z := lineVector (k := k) x
  let B : V ⊗ X.obj ⟶ X.obj ⊗ V := (S.2.β X).hom.hom
  let C : W ⊗ X.obj ⟶ X.obj ⊗ W := (T.2.β X).hom.hom
  have bv : B.app ⟨a*x⟩ (pureTensor V X.obj rfl v z) =
      pureTensor X.obj V p.symm z (centralTransport S x p v) := centralTransport_line S x p v
  have cw : C.app ⟨b*x⟩ (pureTensor W X.obj rfl w z) =
      pureTensor X.obj W q.symm z (centralTransport T x q w) := centralTransport_line T x q w
  apply (lineLeftFiber (V ⊗ W) t.symm).injective
  rw [map_smul]
  refine (centralTransport_line (S ⊗ T) x t (pureTensor V W rfl v w)).symm.trans ?_
  let u := pureTensor (V ⊗ W) X.obj rfl (pureTensor V W rfl v w) z
  change (twistAssociator ω X.obj V W).hom.app _ ((B ▷ W).app _
    ((twistAssociator ω V X.obj W).inv.app _ ((V ◁ C).app _
      ((twistAssociator ω V W X.obj).hom.app _ u)))) = _
  simp only [u, twistAssociator_hom_pureTensor, map_smul, whiskerLeft_pureTensor, cw,
    twistAssociator_inv_pureTensor, whiskerRight_pureTensor, bv, smul_smul]
  have ec : rightConjugation x a = c := mul_left_cancel ((target_eq a x).symm.trans p)
  have ed : rightConjugation x b = d := mul_left_cancel ((target_eq b x).symm.trans q)
  rw [conjugationCochain, ec, ed,div_eq_mul_inv,Units.val_mul,Units.val_mul,
    mul_right_comm (ω a b x : k)]
  rfl

end TwistedGradedVec
end CatLib
