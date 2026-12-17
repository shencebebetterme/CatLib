/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:33:41 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ConjugationReconstruction
public import CatLib.Models.GradedVec.Twist.Reindex

/-! # Invariants in degree one

Maps 𝟙 → Z in the center of Vec_G^ω are determined by an invariant vector
in Z₁. Normalization of ω makes transport in the tensor unit trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} (n : IsNormalizedAssociator ω)
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "D" => Discrete G ⥤ ModuleCat k
local notation "I" => 𝟙_ (Center (TwistedGradedVec ω h))
local notation "e₁" => unitVector (k := k) (rfl : (1 : G) = 1)

include n in
/-- The canonical vector 1 ∈ 𝟙₁ is fixed by transport through any x ∈ G. -/
theorem centralTransport_unit (x : G) (p : 1*x=x*1) :
    centralTransport (I) x p e₁ = e₁ := by
  let X : TwistedGradedVec ω h := line k x
  let v := lineVector (k := k) x
  apply (lineLeftFiber (𝟙_ D) (mul_one x)).injective
  refine (centralTransport_pure (I) X p (one_mul x) e₁ v).symm.trans ?_
  have l : (twistLeftUnitor ω X.obj).inv.app ⟨x⟩ v =
      pureTensor (𝟙_ D) X.obj (one_mul x) e₁ v := by
    rw [twistLeftUnitor_inv_vector ω X.obj (rfl : (1 : G) = 1),n.left,Units.val_one,one_smul]
  change (twistRightUnitor ω X.obj).inv.app ⟨x⟩ ((twistLeftUnitor ω X.obj).hom.app ⟨x⟩
    (pureTensor (𝟙_ D) X.obj (one_mul x) e₁ v)) = pureTensor X.obj (𝟙_ D) (mul_one x) v e₁
  have cancel : (twistLeftUnitor ω X.obj).hom.app ⟨x⟩ ((twistLeftUnitor ω X.obj).inv.app ⟨x⟩ v) =
      v := ((twistLeftUnitor ω X.obj).app ⟨x⟩).inv_hom_id_apply v
  rw [← l,cancel,twistRightUnitor_inv_vector ω X.obj (rfl : (1 : G) = 1),
    n.right,inv_one,Units.val_one,one_smul]

/-- Every vector in 𝟙₁ is a scalar multiple of the canonical vector. -/
theorem unitVector_spans (v : (𝟙_ D).obj ⟨1⟩) : ∃ r : k, v = r • e₁ := by
  let e := unitFiberIso (k := k) (rfl : (1 : G) = 1)
  refine ⟨e.hom v, ?_⟩
  change v = e.hom v • e.inv (1 : k)
  rw [← map_smul]
  change v = e.inv (e.hom v * (1 : k))
  simp

variable {Z : Center (TwistedGradedVec ω h)}

include n in
/-- A graded map 𝟙 → Z lifts to the center if its generator is G-invariant. -/
def homOfInvariant (f : (I).1 ⟶ Z.1)
    (fixed : ∀ (x : G) (p : 1*x=x*1),
      centralTransport Z x p (f.hom.app ⟨1⟩ e₁) = f.hom.app ⟨1⟩ e₁) : (I) ⟶ Z :=
  homOfTransport f (by
    intro a b x p v
    by_cases ha : a = 1
    · subst a
      have hb : b = 1 := mul_left_cancel (p.symm.trans (by simp))
      subst b
      obtain ⟨r,rfl⟩ := unitVector_spans v
      erw [map_smul,centralTransport_unit n,map_smul,map_smul,fixed]
    · have sub := ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero k G a ha)
      rw [show v = 0 from sub.elim _ _,map_zero,map_zero,map_zero,map_zero])

/-- Equality on 1 ∈ 𝟙₁ implies equality of maps 𝟙 → Z. -/
theorem fromUnit_ext {f g : (I) ⟶ Z}
    (e : f.f.hom.app ⟨1⟩ e₁ = g.f.hom.app ⟨1⟩ e₁) : f = g := by
  apply Center.ext
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply NatTrans.ext
  funext ⟨a⟩
  apply ConcreteCategory.hom_ext
  intro v
  by_cases ha : a = 1
  · subst a
    obtain ⟨r,rfl⟩ := unitVector_spans v
    erw [map_smul,map_smul,e]
  · have sub := ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero k G a ha)
    rw [show v = 0 from sub.elim _ _,map_zero,map_zero]

end CatLib.TwistedGradedVec
