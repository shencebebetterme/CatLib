/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:47:27 +08:00
-/
import CatLib.FusionCategory.Center.MugerNondegenerate
import CatLib.FusionCategory.Center.NonzeroDimension
import CatLib.TensorCategory.Center.Fusion.InducedPivotal
import CatLib.TensorCategory.Semisimple.Spherical.Laws
import CatLib.TensorCategory.Pivotal.SphericalTrace

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

section
attribute [local instance] centerRigid
variable (k) (p : PivotalStructure C) (hs : p.IsSpherical)

example (q : PivotalStructure (Center C))
    (h : ∀ X : Center C, (Center.forget C).map (q.iso.hom.app X) = p.iso.hom.app X.1) :
    q = centerPivotal p :=
  TensorCategory.Center.eq_centerPivotal p q h

include hs in
example :
    letI := p
    letI : TraceSpherical C := ⟨p.isTraceSpherical_of_isSpherical k hs⟩
    letI := AdmitsFusion.ofExisting k C
    letI := IsAdditiveSpherical.of_isFusion k (C := C)
    IsAdditiveSpherical.categoryDim k C = TensorCategory.globalDim k C := by
  let := p
  have : TraceSpherical C := ⟨p.isTraceSpherical_of_isSpherical k hs⟩
  let := AdmitsFusion.ofExisting k C
  let := IsAdditiveSpherical.of_isFusion k (C := C)
  exact IsAdditiveSpherical.categoryDim_eq_globalDim k

include hs in
example (h : TensorCategory.globalDim k C ≠ 0) :
    let θ := (centerBraidingTwist p).θ
    TensorCategory.IsModular k θ ∧
      TensorCategory.gaussSum k θ 1 = TensorCategory.globalDim k C ∧
      TensorCategory.gaussSum k θ (-1) = TensorCategory.globalDim k C :=
  centerBraidingTwist_modular_gaussSums k p hs h

#print axioms TensorCategory.Center.eq_centerPivotal
#print axioms FusionCenter.centerBraidingTwist_modular_gaussSums

end

variable [CharZero k]

example : IsMugerNondegenerate (Center C) := isMugerNondegenerate_center k

example (Z : Center C) (h : ∀ Y : Center C, Centralizes Z Y) :
    ∃ n : ℕ, Nonempty (Z ≅ ⨁ fun _ : Fin n => 𝟙_ (Center C)) :=
  (congrFun (isMugerNondegenerate_center (C := C) k) Z).mp (fun Y _ => h Y)

#print axioms CatLib.FusionCenter.isMugerNondegenerate_center
