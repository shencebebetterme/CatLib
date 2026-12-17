/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Vafa.Equations
public import CatLib.TensorCategory.Ribbon.BalancedScalar

import Mathlib.Tactic

/-! # Determinants on simple fusion channels -/

@[expose] public section
noncomputable section
namespace CatLib.Vafa

open CatLib.FusionCenter

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k]

/-- Determinant of a scalar on each block of a finite product of vector spaces
whose dimensions may vary with the index. -/
theorem det_scalar_blocks {ι : Type*} [Fintype ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] [∀ i, FiniteDimensional k (M i)] (s : ι → k) :
    LinearMap.det (LinearMap.pi fun i => s i • (LinearMap.proj i : (∀ j, M j) →ₗ[k] M i)) =
      ∏ i, s i ^ Module.finrank k (M i) := by
  classical
  let b (i) := Module.finBasis k (M i)
  let B := Pi.basis b
  let f := LinearMap.pi fun i => s i • (LinearMap.proj i : (∀ j, M j) →ₗ[k] M i)
  have hf (j) : f (B j) = s j.1 • B j := by
    ext i
    by_cases h : j.1 = i
    · subst i; rfl
    · simp [f, B, Pi.basis_apply, Pi.single_eq_of_ne (Ne.symm h)]
  have hm : LinearMap.toMatrix B B f = Matrix.diagonal fun j => s j.1 := by
    ext i j
    rw [LinearMap.toMatrix_apply', hf]
    by_cases h : i = j
    · subst i; simp [Module.Basis.repr_self]
    · simp [Module.Basis.repr_self, h]
  change LinearMap.det f = _
  rw [← LinearMap.det_toMatrix B, hm, Matrix.det_diagonal, Fintype.prod_sigma]
  simp

variable {C : Type*} [Category* C] [Abelian C] [Linear k C]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Projecting onto a decomposition after an additive functor computes a determinant
from channel scalars, each repeated with the dimension of the projected Hom space. -/
theorem homDet_of_blocks {m : ℕ} {S : C} (V : Fin m → C) (e : S ≅ ⨁ V) (F : C ⥤ C)
    [F.Additive] (W : C) [LocallyFinite k C] (v : F.obj S ⟶ F.obj S) (s : Fin m → k)
    (he : ∀ j (a : W ⟶ F.obj S), (a ≫ v) ≫ F.map (e.hom ≫ biproduct.π V j) =
      s j • (a ≫ F.map (e.hom ≫ biproduct.π V j))) :
    homDet k W v = ∏ j, s j ^ Module.finrank k (W ⟶ F.obj (V j)) := by
  let E := (Linear.homCongr k (Iso.refl W) (F.mapIso e ≪≫ F.mapBiproduct V)).trans
    (homBiproductLinearEquiv k W (F.obj ∘ V))
  let B := LinearMap.pi fun j => s j • (LinearMap.proj j :
    (∀ i, W ⟶ F.obj (V i)) →ₗ[k] (W ⟶ F.obj (V j)))
  have hE (a : W ⟶ F.obj S) (j) : E a j = a ≫ F.map (e.hom ≫ biproduct.π V j) := by
    change ((𝟙 W ≫ a) ≫ F.map e.hom ≫ (F.mapBiproduct V).hom) ≫ biproduct.π _ j = _
    erw [Functor.mapBiproduct_hom, Category.id_comp, Category.assoc, Category.assoc,
      biproduct.lift_π, F.map_comp]
  have hv : E.toLinearMap.comp ((Linear.rightComp k W v).comp E.symm.toLinearMap) = B := by
    apply LinearMap.ext
    intro a
    funext j
    change E (E.symm a ≫ v) j = s j • a j
    rw [hE, he, ← hE, E.apply_symm_apply]
  exact (LinearMap.det_conj _ E).symm.trans
    ((congrArg LinearMap.det hv).trans (det_scalar_blocks k _ s))

end CatLib.Vafa

namespace CatLib.Vafa

open CatLib.FusionCenter

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsFusionCategory k C] [BraidedCategory C]

namespace Balanced
variable (r : BraidingTwist C)

/-- A simple twist is invertible because its categorical component is an isomorphism. -/
def twistUnit (i : SimpleClass C) : kˣ :=
  Units.mk0 (balancedTwistScalar k r i) (balancedTwistScalar_ne_zero k r i)

/-- Schur's scalar also computes the component on any representative. -/
theorem twist_of_simple (X : C) [Simple X] :
    ((twistUnit k r (SimpleClass.of X) : kˣ) : k) • 𝟙 X = r.θ.hom.app X := by
  let e := SimpleClass.repOfIso X
  apply (cancel_epi e.hom).1
  have h := r.θ.hom.naturality e.hom
  change e.hom ≫ r.θ.hom.app X = r.θ.hom.app (SimpleClass.of X).rep ≫ e.hom at h
  rw [← balancedTwistScalar_smul_id k r (SimpleClass.of X)] at h
  simpa [twistUnit] using h.symm

private theorem balanced_simple (X Y : C) [Simple X] [Simple Y] :
    r.θ.hom.app (X ⊗ Y) =
      ((twistUnit k r (SimpleClass.of X) * twistUnit k r (SimpleClass.of Y) : kˣ) : k) •
        (doubleBraiding X Y).hom := by
  rw [r.tensor, ← twist_of_simple k r X, ← twist_of_simple k r Y, MonoidalCategory.tensorHom_def]
  simp [smul_smul, mul_comm]

private theorem divide_smul {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    (a b : Kˣ) (x y : H) (h : (a : K) • x = (b : K) • y) : x = ((b / a : Kˣ) : K) • y := by
  change a • x = b • y at h
  change x = (b / a) • y
  rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul]

/-- The double braiding acts by the ratio of the three simple twists on a
multiplicity space. -/
theorem doubleBraiding_channel {X Y Z : C} [Simple X] [Simple Y] [Simple Z] (f : Z ⟶ X ⊗ Y) :
    f ≫ (doubleBraiding X Y).hom =
      ((twistUnit k r (SimpleClass.of Z) /
        (twistUnit k r (SimpleClass.of X) * twistUnit k r (SimpleClass.of Y)) : kˣ) : k) • f := by
  have h := r.θ.hom.naturality f
  change f ≫ r.θ.hom.app (X ⊗ Y) = r.θ.hom.app Z ≫ f at h
  erw [balanced_simple k r X Y, ← twist_of_simple k r Z, Linear.comp_smul, Linear.smul_comp,
    Category.id_comp] at h
  exact divide_smul _ _ _ _ h

/-- The same scalar acts on a projection to a simple quotient. -/
theorem doubleBraiding_channel_proj {X Y Z : C} [Simple X] [Simple Y] [Simple Z]
    (f : X ⊗ Y ⟶ Z) : (doubleBraiding X Y).hom ≫ f =
      ((twistUnit k r (SimpleClass.of Z) /
        (twistUnit k r (SimpleClass.of X) * twistUnit k r (SimpleClass.of Y)) : kˣ) : k) • f := by
  have h := r.θ.hom.naturality f
  change f ≫ r.θ.hom.app Z = r.θ.hom.app (X ⊗ Y) ≫ f at h
  rw [balanced_simple k r X Y, ← twist_of_simple k r Z, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id] at h
  exact divide_smul _ _ _ _ h.symm

end Balanced

section Determinants
variable [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

omit [BraidedCategory C] in
/-- Regroup the determinant factors by intrinsic simple class. -/
theorem homDet_of_simple_channels (S W : C) (F : C ⥤ C) [F.Additive] (v : F.obj S ⟶ F.obj S)
    (s : SimpleClass C → k) (hs : ∀ (U : C) [Simple U] (p : S ⟶ U) (a : W ⟶ F.obj S),
      (a ≫ v) ≫ F.map p = s (SimpleClass.of U) • (a ≫ F.map p)) :
    homDet k W v = ∏ i : SimpleClass C, s i ^
      (Module.finrank k (i.rep ⟶ S) * Module.finrank k (W ⟶ F.obj i.rep)) := by
  classical
  obtain ⟨m, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) S
  let (j : Fin m) : Simple (V j) := hV j
  rw [homDet_of_blocks k V e F W v (fun j => s (SimpleClass.of (V j)))
    (fun j a => hs (V j) (e.hom ≫ biproduct.π V j) a)]
  have counts (i : SimpleClass C) :
      Module.finrank k (i.rep ⟶ S) = ∑ j, if i = SimpleClass.of (V j) then 1 else 0 := by
    refine (hom_finrank_map_of_decomposition k e (𝟭 C) i.rep).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    change Module.finrank k (i.rep ⟶ V j) = _
    rw [finrank_hom_simple_simple k, ← SimpleClass.of_eq_iff, SimpleClass.of_rep]
  simp_rw [counts, Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  simp only [ite_mul, one_mul, zero_mul, pow_ite, pow_zero, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true]
  rw [(Linear.homCongr k (Iso.refl W) (F.mapIso (SimpleClass.repOfIso (V j)))).finrank_eq]

namespace Balanced
variable (r : BraidingTwist C)

/-- The eigenvalue of double braiding involving simple labels `a,b` and channel `c`. -/
def channelScalar (a b c : SimpleClass C) : kˣ :=
  twistUnit k r c / (twistUnit k r a * twistUnit k r b)

/-- The multiplicative determinant identity in terms of the three fusion channels. -/
theorem channel_determinants (i j m b : SimpleClass C) :
    (∏ p : SimpleClass C, channelScalar k r p m b ^
      (fusionMultiplicity k i.rep j.rep p.rep * fusionMultiplicity k p.rep m.rep b.rep)) =
    (∏ p : SimpleClass C, channelScalar k r i m p ^
      (fusionMultiplicity k i.rep m.rep p.rep * fusionMultiplicity k p.rep j.rep b.rep)) *
    (∏ p : SimpleClass C, channelScalar k r j m p ^
      (fusionMultiplicity k j.rep m.rep p.rep * fusionMultiplicity k i.rep p.rep b.rep)) := by
  let X := i.rep
  let Y := j.rep
  let Z := m.rep
  let W := b.rep
  have lhs := homDet_of_simple_channels k (X ⊗ Y) W (tensorRight Z) (doubleBraiding (X ⊗ Y) Z).hom
    (fun p => (channelScalar k r p m b : k)) (by
      intro U _ p a
      change (a ≫ ((β_ (X ⊗ Y) Z).hom ≫ (β_ Z (X ⊗ Y)).hom)) ≫ p ▷ Z = _
      rw [Category.assoc, Category.assoc, ← BraidedCategory.braiding_naturality_right,
        ← BraidedCategory.braiding_naturality_left_assoc]
      have h := doubleBraiding_channel k r (a ≫ p ▷ Z)
      simpa [channelScalar, W, Z, doubleBraiding, Category.assoc] using h)
  have mid := homDet_of_simple_channels k (X ⊗ Z) W (tensorRight Y) ((doubleBraiding X Z).hom ▷ Y)
    (fun p => (channelScalar k r i m p : k)) (by
      intro U _ p a
      change (a ≫ (doubleBraiding X Z).hom ▷ Y) ≫ p ▷ Y = _
      rw [Category.assoc, ← comp_whiskerRight, doubleBraiding_channel_proj k r p]
      simp [channelScalar, X, Z])
  have rhs := homDet_of_simple_channels k (Y ⊗ Z) W (tensorLeft X) (X ◁ (doubleBraiding Y Z).hom)
    (fun p => (channelScalar k r j m p : k)) (by
      intro U _ p a
      change (a ≫ X ◁ (doubleBraiding Y Z).hom) ≫ X ◁ p = _
      rw [Category.assoc, ← whiskerLeft_comp, doubleBraiding_channel_proj k r p]
      simp [channelScalar, Y, Z])
  have h := doubleBraiding_tensor_det k W X Y Z
  rw [lhs, mid, rhs] at h
  exact Units.ext (by simpa [X,Y,Z,W, fusionMultiplicity] using h)

end Balanced
end Determinants

/-! ## Specialization to a ribbon twist -/

variable (r : RibbonStructure C)

/-- The unit representing the ribbon twist scalar on a simple. -/
abbrev twistUnit (i : SimpleClass C) : kˣ := Balanced.twistUnit k r.toBraidingTwist i

/-- Schur's scalar also computes the component on any representative. -/
theorem twist_of_simple (X : C) [Simple X] :
    ((twistUnit k r (SimpleClass.of X) : kˣ) : k) • 𝟙 X = r.θ.hom.app X :=
  Balanced.twist_of_simple k r.toBraidingTwist X

/-- The ribbon duality axiom gives the same twist scalar on the dual label. -/
theorem twistUnit_dual (i : SimpleClass C) : twistUnit k r (fusionDualClass k i) = twistUnit k r i := by
  let : Simple (i.repᘁ) := simple_rightDual k i.rep
  have h := r.ribbon i.rep
  rw [← twistScalar_smul_id k r i] at h
  have hs : rightAdjointMate (twistScalar k r i • 𝟙 i.rep) =
      twistScalar k r i • rightAdjointMate (𝟙 i.rep) := by simp [rightAdjointMate]
  rw [hs, rightAdjointMate_id, ← twist_of_simple k r (i.repᘁ)] at h
  exact Units.ext ((smul_left_injective k (id_nonzero (i.repᘁ))) h.symm)

/-- The double braiding acts by the ratio of the three simple twists on a
multiplicity space. -/
theorem doubleBraiding_channel {X Y Z : C} [Simple X] [Simple Y] [Simple Z] (f : Z ⟶ X ⊗ Y) :
    f ≫ (doubleBraiding X Y).hom =
      ((twistUnit k r (SimpleClass.of Z) /
        (twistUnit k r (SimpleClass.of X) * twistUnit k r (SimpleClass.of Y)) : kˣ) : k) • f :=
  Balanced.doubleBraiding_channel k r.toBraidingTwist f

/-- The same scalar acts on a projection to a simple quotient. -/
theorem doubleBraiding_channel_proj {X Y Z : C} [Simple X] [Simple Y] [Simple Z]
    (f : X ⊗ Y ⟶ Z) : (doubleBraiding X Y).hom ≫ f =
      ((twistUnit k r (SimpleClass.of Z) /
        (twistUnit k r (SimpleClass.of X) * twistUnit k r (SimpleClass.of Y)) : kˣ) : k) • f :=
  Balanced.doubleBraiding_channel_proj k r.toBraidingTwist f

/-- The double braiding scalar on a ribbon fusion channel. -/
abbrev channelScalar (a b c : SimpleClass C) : kˣ :=
  Balanced.channelScalar k r.toBraidingTwist a b c

variable [Fintype (SimpleClass C)]

/-- The multiplicative determinant identity in terms of the three fusion channels. -/
theorem channel_determinants (i j m b : SimpleClass C) :
    (∏ p : SimpleClass C, channelScalar k r p m b ^
      (fusionMultiplicity k i.rep j.rep p.rep * fusionMultiplicity k p.rep m.rep b.rep)) =
    (∏ p : SimpleClass C, channelScalar k r i m p ^
      (fusionMultiplicity k i.rep m.rep p.rep * fusionMultiplicity k p.rep j.rep b.rep)) *
    (∏ p : SimpleClass C, channelScalar k r j m p ^
      (fusionMultiplicity k j.rep m.rep p.rep * fusionMultiplicity k i.rep p.rep b.rep)) :=
  Balanced.channel_determinants k r.toBraidingTwist i j m b

end CatLib.Vafa
