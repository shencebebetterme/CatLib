/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:42:54 +08:00
-/
module

public import CatLib.TensorCategory.TensorAutoequivalence
public import CatLib.GroupTheory.OuterCohomology
public import CatLib.Models.GradedVec.Twist.InductionKernel
public import CatLib.Models.GradedVec.Twist.ScalarTensorators

/-! # Tensor automorphisms of Vec_G -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory GradedVec ScalarCocycle TensorAutEquivClass FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜]
variable {G : Type} [Group G] [Fintype G]
local notation "V" => Untwisted 𝕜 G
local notation "π₂" => classes G 𝕜ˣ
attribute [local instance] centerRigid

abbrev TensorAutParameters (G : Type) [Group G] :=
  SemidirectProduct (ScalarH2 G 𝕜ˣ) (MulAut G) (action G 𝕜ˣ)

def realizeAut (t : TensorAutParameters (𝕜 := 𝕜) G) : TensorAutEquivClass 𝕜 V :=
  of ⟨scalarAuto t.right⁻¹ (Function.surjInv classes_surjective t.left)⟩

omit [Fintype G] [IsAlgClosed 𝕜] in
theorem realizeAut_apply (p : MulAut G) (j : scalarCocycles G 𝕜ˣ) :
    realizeAut (𝕜 := 𝕜) (G := G) ⟨π₂ j,p⟩ = of ⟨scalarAuto p⁻¹ j⟩ :=
  of_eq_iff.mpr (scalarAuto_congr _ _ _ (Function.surjInv_eq classes_surjective _))

def realizeAutHom (G : Type) [Group G] [Fintype G] :
    TensorAutParameters (𝕜 := 𝕜) G →* TensorAutEquivClass 𝕜 (Untwisted 𝕜 G) :=
  MonoidHom.mk' realizeAut (by
    rintro ⟨c,p⟩ ⟨d,q⟩
    obtain ⟨j,rfl⟩ := classes_surjective c
    obtain ⟨l,rfl⟩ := classes_surjective d
    change realizeAut (𝕜 := 𝕜) (G := G) ⟨classes G 𝕜ˣ j * onClasses p (classes G 𝕜ˣ l),p*q⟩ = _
    rw [onClasses_apply,← map_mul,realizeAut_apply,realizeAut_apply,realizeAut_apply,
      of_mul,mul_inv_rev]
    exact of_eq_iff.mpr (scalarAuto_comp _ _ _ _).symm)

omit [Fintype G] [IsAlgClosed 𝕜] in
theorem scalarAuto_degree_eq {p q : MulAut G} {j l : scalarCocycles G 𝕜ˣ}
    (e : scalarAuto p j ≅ scalarAuto q l) : p = q := by
  ext a
  by_contra ne
  let X := line 𝕜 (p a)
  let i : ModuleCat.of 𝕜 𝕜 ≅ (eval 𝕜 (q a)).obj X :=
    (lineSelf 𝕜 (p a)).symm ≪≫ (eval 𝕜 a).mapIso (e.app X)
  let := line_off (k := 𝕜) ne
  have : Subsingleton 𝕜 := i.toLinearEquiv.injective.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : 𝕜) 1)

theorem realizeAut_bijective : Function.Bijective (realizeAutHom (𝕜 := 𝕜) G) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    rintro ⟨c,p⟩ h
    obtain ⟨j,rfl⟩ := classes_surjective c
    change realizeAut (𝕜 := 𝕜) (G := G) ⟨π₂ j,p⟩ = 1 at h
    rw [realizeAut_apply] at h
    have m : MonoidallyIsomorphic (scalarAuto p⁻¹ j) (𝟭 (V)) := of_eq_iff.mp h
    have d : inductionClass p⁻¹ j = 1 :=
      ((induce_eq_iff 𝕜 _ _).mpr (m.whiskerLeft (Center.forget V))).trans (induce_id 𝕜)
    have hj := ((inductionClass_eq_one_iff _ _).mp d).2
    have unit : realizeAut (𝕜 := 𝕜) (G := G) ⟨π₂ 1,1⟩ = 1 := by
      rw [map_one]
      exact map_one (realizeAutHom (𝕜 := 𝕜) G)
    rw [realizeAut_apply,inv_one] at unit
    obtain ⟨e,_⟩ : MonoidallyIsomorphic (scalarAuto p⁻¹ j) (scalarAuto 1 1) :=
      of_eq_iff.mp (h.trans unit.symm)
    have hp := inv_eq_one.mp (scalarAuto_degree_eq e)
    rw [hj,hp]
    rfl
  · intro a
    refine Quotient.inductionOn a fun F => ?_
    obtain ⟨p,j,h⟩ := exists_scalarAuto F.functor
    refine ⟨⟨π₂ j,p⁻¹⟩,?_⟩
    change realizeAut (𝕜 := 𝕜) (G := G) ⟨π₂ j,p⁻¹⟩ = of F
    rw [realizeAut_apply,inv_inv]
    exact of_eq_iff.mpr h.symm

/-- Nikshych–Riepel, Proposition 4.1. -/
def tensorAutEquiv (G : Type) [Group G] [Fintype G] :
    TensorAutParameters (𝕜 := 𝕜) G ≃* TensorAutEquivClass 𝕜 (Untwisted 𝕜 G) :=
  MulEquiv.ofBijective (realizeAutHom (𝕜 := 𝕜) G) realizeAut_bijective

end CatLib.TwistedGradedVec
