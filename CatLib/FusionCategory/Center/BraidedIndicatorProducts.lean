/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:04:59 +08:00
-/
module

public import CatLib.FusionCategory.Center.CongruenceVacuum
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.Modular.PairColumns

/-! # Degree-one indicators of the two braided embeddings into the center

For a braided fusion category, the positive and reverse braidings lift a
pair of objects to its center. The degree-one indicator of their tensor
product recovers the coefficients of multiplication downstairs. This is the
categorical multiplicity calculation in Ng–Schauenburg, Lemma 6.6.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CongruenceProjection
open scoped Classical MatrixGroups
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "V" => EuclideanSpace ℂ L
local notation "W" => EuclideanSpace ℂ J

/-- Multiplicity vector of an arbitrary central object. -/
def centerObjectVector (X : Center C) : W :=
  (WithLp.equiv 2 _).symm (fun i : J => (Module.finrank ℂ (i.rep ⟶ X) : ℂ))

omit [Fintype (SimpleClass C)] in
/-- The degree-one indicator evaluated linearly on all simple summands of a
central object is its ordinary multiplicity after forgetting the half-braiding. -/
theorem centerIndicator_objectVector (a : L) (X : Center C) :
    centerIndicator p r ht a.rep 0 0 (centerObjectVector X) =
      (Module.finrank ℂ (a.rep ⟶ X.1) : ℂ) := by
  simp only [centerIndicator,show (0:ℤ)=((0:ℕ):ℤ) from rfl,generalizedIndicator_degree_one,
    pow_zero,mul_one]
  change ∑ j : J, (Module.finrank ℂ (j.rep ⟶ X) : ℂ) * (Module.finrank ℂ (j.rep.1 ⟶ a.rep) : ℂ) = _
  simp_rw [←simple_hom_finrank_swap ℂ a.rep]
  exact_mod_cast (hom_finrank_image ℂ (Center.forget C) a.rep X).symm

/-- The central indicator as a complex-linear functional on the modular representation. -/
def centerIndicatorLinear (Y : C) (m : ℕ) (l : ℤ) : W →ₗ[ℂ] ℂ where
  toFun := centerIndicator p r ht Y m l
  map_add' x y := by simp [centerIndicator,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by simp [centerIndicator,mul_assoc,Finset.mul_sum]

section Braided
variable [BraidedCategory C]

/-- The product of the positive lift of X and the reverse-braided lift of Y. -/
def braidedPairLift (X Y : C) : Center C :=
  Center.ofBraidedObj X ⊗ @Center.ofBraidedObj C _ _ (reverseBraiding C) Y

omit [Fintype (SimpleClass C)] in
/-- The degree-one indicator on a pair of braided lifts is the corresponding
fusion coefficient. The lifts need not be simple in the center. -/
theorem centerIndicator_braidedPair (i j a : L) :
    centerIndicator p r ht a.rep 0 0 (centerObjectVector (braidedPairLift i.rep j.rep)) =
      (fusionMultiplicity ℂ i.rep j.rep a.rep : ℂ) :=
  centerIndicator_objectVector p r ht _ _

/-- Extend the two braided embeddings linearly in each variable on the simple basis. -/
def braidedPairVector (v w : V) : W :=
  ∑ i : L, ∑ j : L, (v i*w j) • centerObjectVector (braidedPairLift i.rep j.rep)

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- Equivariance of the double-center pairing can be checked on the actual
central objects obtained from pairs of simples. -/
theorem braidedPair_equivariant_of_columns (R : W →ₗ[ℂ] W) (f g : V →ₗ[ℂ] V)
    (columns : ∀ i j : L, R (centerObjectVector (braidedPairLift i.rep j.rep)) =
      braidedPairVector (f (basisVector i)) (g (basisVector j))) (v w : V) :
    R (braidedPairVector v w) = braidedPairVector (f v) (g w) :=
  equivariant_pair_of_columns _ _ _ _ columns v w

theorem centerIndicator_braidedPairVector (a : L) (v w : V) :
    centerIndicator p r ht a.rep 0 0 (braidedPairVector v w) =
      ∑ i : L, ∑ j : L, v i*w j*(fusionMultiplicity ℂ i.rep j.rep a.rep : ℂ) := by
  change centerIndicatorLinear p r ht _ _ _ _ = _
  simp only [braidedPairVector,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (v i*w j*·) (centerIndicator_braidedPair p r ht i j a)

/-- With the second central factor the vacuum, the degree-one indicators
recover every coordinate of an arbitrary vector downstairs. -/
theorem centerIndicator_braidedPairVector_unit (a : L) (v : V) :
    centerIndicator p r ht a.rep 0 0 (braidedPairVector v (basisVector (fusionUnitClass ℂ))) = v a := by
  have unit (i : L) : fusionMultiplicity ℂ i.rep (fusionUnitClass (C:=C) ℂ).rep a.rep =
      if a=i then 1 else 0 :=
    (Linear.homCongr ℂ (Iso.refl a.rep) (whiskerLeftIso i.rep (fusionUnitClassRepIso ℂ) ≪≫ ρ_ i.rep)).finrank_eq.trans
      (simpleClass_hom_finrank ℂ a i)
  rw [centerIndicator_braidedPairVector]
  simp [basisVector,unit]

end Braided
end CatLib.FusionCenter
