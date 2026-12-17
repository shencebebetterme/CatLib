/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:09:02 +08:00
-/
module

public import CatLib.FusionCategory.Center.BraidedPairTwist
public import CatLib.Modular.DoubledRepresentation

/-! # Reduction of the principal kernel to the degree-one indicators of two centers

Ng–Schauenburg, Lemma 6.6 and Theorem 6.7. The tensor of a positive and
a reverse-braided lift is used directly, so this deduction does not require
a choice of a numbering of the simple objects of the double center.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CongruenceProjection ModularGroup
open scoped Classical MatrixGroups
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  [IsFusionCategory ℂ (Center (Center C))] [Fintype (SimpleClass (Center (Center C)))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
  (r₂ : RibbonStructure (Center (Center C)))
  (ht₂ : CenterTwistInducedBy (centerPivotal p) r₂.toBraidingTwist)
local notation "ρ" => centerModularRepresentation p hs r ht
local notation "R" => centerModularRepresentation (centerPivotal p) (centerPivotal_spherical hs) r₂ ht₂
local notation "N" => ribbonTwistLevel r
local notation "vac" => basisVector (fusionUnitClass (C := Center C) ℂ)
local notation "Q" => braidedPairVector (C := Center C)

omit [IsFusionCategory ℂ (Center (Center C))] [Fintype (SimpleClass (Center (Center C)))] in
/-- If the twist acts on a central object by a scalar, every simple constituent
has that twist. The inverse twist in the modular action therefore acts on
the entire multiplicity vector by the reciprocal scalar. -/
theorem centerModular_T_objectVector (X : Center C) (a : ℂ)
    (tw : r.θ.hom.app X = a • 𝟙 X) :
    ρ T (centerObjectVector X) = a⁻¹ • centerObjectVector X := by
  ext j
  unfold centerModularRepresentation
  rw [(exists_center_modular_representation p hs r ht).choose_spec.2]
  change (twistScalar ℂ r j)⁻¹ * (Module.finrank ℂ (j.rep ⟶ X) : ℂ) =
    a⁻¹ * (Module.finrank ℂ (j.rep ⟶ X) : ℂ)
  by_cases z : Module.finrank ℂ (j.rep ⟶ X)=0
  · simp [z]
  · obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero z)
    have nat := r.θ.hom.naturality f
    change f ≫ r.θ.hom.app X = r.θ.hom.app j.rep ≫ f at nat
    rw [tw,←twistScalar_smul_id ℂ r j,Linear.comp_smul,Linear.smul_comp] at nat
    have eq : a = twistScalar ℂ r j := smul_left_injective ℂ hf (by simpa using nat)
    rw [eq]

/-- The translation generator on the double center acts with opposite
orientations on the two factors of a braided pair. -/
theorem doubleCenter_braidedPair_T (x y) : R T (Q x y) = Q (ρ T x) (ρ T⁻¹ y) := by
  have comp (X : Center C) :
      r.θ.hom.app X ≫ (drinfeldIso X).hom = (centerPivotal p).iso.hom.app X := by
    ext
    exact (congrArg ((r.θ.hom.app X).f ≫ ·) (centerDrinfeldIso_underlying X)).trans (ht X)
  have entry (v) (j) : ρ T v j = (twistScalar ℂ r j)⁻¹ * v j :=
    (exists_center_modular_representation p hs r ht).choose_spec.2 v j
  have inverse (j) : ρ T⁻¹ y j = twistScalar ℂ r j * y j := by
    have v : ρ T (ρ T⁻¹ y) = y := by rw [map_inv]; exact (ρ T).apply_symm_apply y
    have h := (entry (ρ T⁻¹ y) j).symm.trans (congrArg (· j) v)
    have nz := centerTwistScalar_ne_zero r j
    change (twistScalar ℂ r j)⁻¹ * (ρ T⁻¹ y) j = y j at h
    rw [←h,←mul_assoc,mul_inv_cancel₀ nz,one_mul]
  simp only [braidedPairVector,map_sum,map_smul,entry,inverse]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [centerModular_T_objectVector (centerPivotal p) (centerPivotal_spherical hs) r₂ ht₂ _ _
    (braidedPairLift_twist (centerPivotal p) r comp r₂ ht₂ i j),smul_smul]
  congr 1
  simp only [mul_inv_rev,inv_inv]
  ring

/-- The two degree-one indicator invariances and the double-center generator
identities imply the full principal kernel of the normalized center action. -/
theorem centerCongruenceKernel_of_doubleIndicators
    (single : ∀ g∈CongruenceSubgroup.Gamma N, ∀ (a : SimpleClass C) v,
      centerIndicator p r ht a.rep 0 0 (ρ g v) = centerIndicator p r ht a.rep 0 0 v)
    (double : ∀ g∈CongruenceSubgroup.Gamma N, ∀ (a : SimpleClass (Center C)) v,
      centerIndicator (centerPivotal p) r₂ ht₂ a.rep 0 0 (R g v) =
        centerIndicator (centerPivotal p) r₂ ht₂ a.rep 0 0 v)
    (s : ∀ i j : SimpleClass (Center C), R S (centerObjectVector (braidedPairLift i.rep j.rep)) =
      Q (ρ S (basisVector i)) (ρ S⁻¹ (basisVector j))) :
    CenterCongruenceKernel p hs r ht := by
  let P : SL(2,ℤ) →* Equiv.Perm _ := {
    toFun := fun g => (ρ g).toEquiv
    map_one' := by rw [map_one]; rfl
    map_mul' := fun _ _ => by rw [map_mul]; rfl }
  let D : SL(2,ℤ) →* Equiv.Perm _ := {
    toFun := fun g => (R g).toEquiv
    map_one' := by rw [map_one]; rfl
    map_mul' := fun _ _ => by rw [map_mul]; rfl }
  let K := CongruenceSubgroup.Gamma N
  let : K.Normal := CongruenceSubgroup.Gamma_normal _
  intro g hg
  have fixed := centerVacuum_fixed_of_indicator_invariance p hs r ht K single (modularReverse g)
    (modularReverse_mem_Gamma hg)
  apply LinearIsometryEquiv.ext
  intro v
  ext a
  change ρ g v a = v a
  have eq := modularPair_equivariant_of_generators Q P D
    (braidedPair_equivariant_of_columns (R S).toLinearEquiv.toLinearMap
      (ρ S).toLinearEquiv.toLinearMap (ρ S⁻¹).toLinearEquiv.toLinearMap s)
    (doubleCenter_braidedPair_T p hs r ht r₂ ht₂) g v vac
  change R g (Q v vac) = Q (ρ g v) (ρ (modularReverse g) vac) at eq
  rw [fixed] at eq
  have indicators := double g hg a (Q v vac)
  rwa [eq,centerIndicator_braidedPairVector_unit,centerIndicator_braidedPairVector_unit] at indicators

end CatLib.FusionCenter
