/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:24:46 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Category
public import CatLib.TensorCategory.Recoupling.Pentagon

/-! # Vertex gauges give linear monoidal equivalences

Multiplying every basis vector in the channel `(a,b;c)` by `u(a,b,c)`
rescales the two fusion paths of the associator. A gauge relating two
recouplings automatically has constant unit coefficients, by the triangle.
The tensorator below realizes the change of basis on graded vector spaces.
-/

@[expose] public section

universe z
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.Recoupling
open CategoryTheory MonoidalCategory FusionChannels

variable {I : Type z} {M : Type} {k : Type z} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M} {A B : N.Recoupling k} {u : I → I → I → kˣ}
set_option backward.isDefEq.respectTransparency false

/-- A scalar vertex gauge has `F_B = (u_left / u_right) F_A`, where each
path contributes the product of its two vertex factors. -/
def IsGauge (A B : N.Recoupling k) (u : I → I → I → kˣ) : Prop :=
  ∀ a b c d p q, B.F a b c d p q =
    (↑(u a b p.1 * u p.1 c d * (u b c q.1 * u a q.1 d)⁻¹ : kˣ) : k) * A.F a b c d p q

namespace IsGauge
variable (h : A.IsGauge B u)

include h in
/-- The gauge equation in the form `F_B · u_right = u_left · F_A`. -/
theorem equation (a b c d : I) (p q : Path I M) :
    B.F a b c d p q * ((u b c q.1 : k) * (u a q.1 d : k)) =
      ((u a b p.1 : k) * (u p.1 c d : k)) * A.F a b c d p q := by
  rw [h, mul_right_comm, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul]

include h in
/-- The triangle on an allowed channel implies `u(a,1,a) = u(1,b,b)`. -/
theorem unit_eq (a b d : I) (i : M) (hi : N.allows a b d i) :
    u a N.unit a = u N.unit b b := by
  have t := h.equation a N.unit b d (a,N.unitSlot,i) (b,N.unitSlot,i)
  rw [A.triangle _ _ _ _ hi, B.triangle _ _ _ _ hi, ite_eq_left rfl, one_mul, mul_one] at t
  exact Units.ext (mul_right_cancel₀ (u a b d).ne_zero t.symm)

include h in
theorem unit_left (a : I) : u N.unit a a = u N.unit N.unit N.unit :=
  (h.unit_eq N.unit a a N.unitSlot (by simp [N.unit_left])).symm

include h in
theorem unit_right (a : I) : u a N.unit a = u N.unit N.unit N.unit :=
  h.unit_eq a N.unit a N.unitSlot (by simp [N.unit_right])

end IsGauge

section Tensorator
variable (N) (u : I → I → I → kˣ)

/-- Scale the `(a,b;c)` summand of the graded tensor product by `u(a,b,c)`. -/
def gaugeMap (X Y : GradedVec k I) : N.tensor X Y ⟶ N.tensor X Y :=
  hom fun c => N.desc X Y c fun a b i => (u a b c : k) • N.pure X Y a b c i

@[simp] theorem gaugeMap_pure (X Y : GradedVec k I) (a b c : I) (i : M)
    (x : Fiber X a) (y : Fiber Y b) :
    component (gaugeMap N u X Y) c (N.pure X Y a b c i x y) =
      (u a b c : k) • N.pure X Y a b c i x y := by
  by_cases h : N.allows a b c i
  · simp [gaugeMap, h]
  · simp [pure, h]

/-- Rescaling every allowed summand is invertible with inverse gauge `u⁻¹`. -/
def gaugeTensor (X Y : GradedVec k I) : N.tensor X Y ≅ N.tensor X Y where
  hom := gaugeMap N u X Y
  inv := gaugeMap N u⁻¹ X Y
  hom_inv_id := by
    apply N.tensor_hom_ext
    intros
    simp only [component_comp, gaugeMap_pure, map_smul, Pi.inv_apply, smul_smul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul, component_id]
  inv_hom_id := by
    apply N.tensor_hom_ext
    intros
    simp only [component_comp, gaugeMap_pure, map_smul, Pi.inv_apply, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul, component_id]

/-- Degree-preserving maps commute with the scalar on every trivalent channel. -/
theorem gaugeMap_natural {X Y X' Y' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y') :
    N.tensorHom f g ≫ gaugeMap N u X' Y' = gaugeMap N u X Y ≫ N.tensorHom f g := by
  apply N.tensor_hom_ext
  intros
  simp only [component_comp, tensorHom_pure, gaugeMap_pure, map_smul]

/-- The unit comparison scales the vacuum line by `u(1,1,1)⁻¹`. -/
def gaugeUnit : N.tensorUnit k ≅ N.tensorUnit k where
  hom := hom fun _ => (↑((u N.unit N.unit N.unit)⁻¹ : kˣ) : k) • LinearMap.id
  inv := hom fun _ => (u N.unit N.unit N.unit : k) • LinearMap.id
  hom_inv_id := by
    apply hom_ext
    intro c
    ext x
    simp only [component_comp, component_hom, LinearMap.smul_apply, LinearMap.id_apply,
      smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, component_id]
  inv_hom_id := by
    apply hom_ext
    intro c
    ext x
    simp only [component_comp, component_hom, LinearMap.smul_apply, LinearMap.id_apply,
      smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, component_id]

end Tensorator

namespace IsGauge
variable (h : A.IsGauge B u)
include h

/-- The associativity diagram reduces, on pure tensors, to the equality
of the two weighted path coefficients. -/
theorem tensor_assoc (X Y Z : GradedVec k I) :
    N.tensorHom (gaugeMap N u X Y) (𝟙 Z) ≫ gaugeMap N u (N.tensor X Y) Z ≫
      assocHom A X Y Z =
    assocHom B X Y Z ≫ N.tensorHom (𝟙 X) (gaugeMap N u Y Z) ≫
      gaugeMap N u X (N.tensor Y Z) := by
  apply N.leftTriple_hom_ext
  intro a b c d t i j x y z
  simp only [component_comp, tensorHom_pure, component_id, gaugeMap_pure, LinearMap.map_smul,
    LinearMap.smul_apply, assocHom_pure, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [← mul_smul]
  rw [h.equation, mul_assoc]

theorem tensor_left (X : GradedVec k I) :
    (N.leftUnitor X).hom = N.tensorHom (gaugeUnit N u).hom (𝟙 X) ≫
      gaugeMap N u (N.tensorUnit k) X ≫ (N.leftUnitor X).hom := by
  apply (cancel_epi (N.leftUnitor X).inv).mp
  rw [Iso.inv_hom_id]
  apply hom_ext
  intro c
  ext x
  simp only [component_comp, leftUnitor, component_hom, tensorHom_pure, gaugeUnit,
    LinearMap.smul_apply, LinearMap.id_apply, component_id, map_smul, gaugeMap_pure,
    h.unit_left, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
    leftUnitorHom_pure, unitCoeff_generator]

theorem tensor_right (X : GradedVec k I) :
    (N.rightUnitor X).hom = N.tensorHom (𝟙 X) (gaugeUnit N u).hom ≫
      gaugeMap N u X (N.tensorUnit k) ≫ (N.rightUnitor X).hom := by
  apply (cancel_epi (N.rightUnitor X).inv).mp
  rw [Iso.inv_hom_id]
  apply hom_ext
  intro c
  ext x
  simp only [component_comp, rightUnitor, component_hom, LinearMap.flip_apply,
    tensorHom_pure, gaugeUnit, LinearMap.smul_apply, LinearMap.id_apply, component_id,
    map_smul, gaugeMap_pure, h.unit_right, smul_smul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_smul, rightUnitorHom_pure, unitCoeff_generator]

omit h in
/-- Gauging fixes each graded space and linear map. The tensor structure
on the resulting equivalence is the channelwise rescaling by `u`. -/
def equivalence (_h : A.IsGauge B u) : A.Space ≌ B.Space :=
  CategoryTheory.Equivalence.refl

instance equivalence_linear : h.equivalence.functor.Linear k :=
  inferInstanceAs ((𝟭 (GradedVec k I)).Linear k)

instance equivalence_monoidal : h.equivalence.functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := gaugeUnit N u
    μIso := gaugeTensor N u
    μIso_hom_natural_left := fun {_ _} f Z => gaugeMap_natural N u f (𝟙 Z)
    μIso_hom_natural_right := fun {_ _} Z f => gaugeMap_natural N u (𝟙 Z) f
    associativity := h.tensor_assoc
    left_unitality := h.tensor_left
    right_unitality := h.tensor_right }

end IsGauge
end CatLib.FusionMultiplicity.Rules.Recoupling
