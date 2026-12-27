/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:15:49 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardPullback
public import CatLib.FusionCategory.Grading.PicardReassociationTorsor

/-! # Restricting the torsor of balanced associators

A comparison of the homogeneous sums for a group homomorphism restricts
the systems of associators. Twisting by a three-cocycle commutes with this
comparison, with the cocycle pulled back in the three degree variables.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe u
variable {k H G : Type u} [Field k] [Group H] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] {P : PicardMultiplication k G B} (f : H →* G)
    (a : P.CoherentReassociation) (b : (P.comap f).CoherentReassociation)
local notation "Q" => P.comap f
local notation "J" => P.comapFunctor f
local notation "D" x => OrthogonalSum.Products.Comparisons.reassociation
    (PicardMultiplication.comparisons _ (Subtype.val x))

/-- A coherent associator pulls back to a coherent associator together
with a comparison on the same homogeneous objects. -/
theorem exists_comap :
    ∃ b : (Q).CoherentReassociation, Nonempty ((D b).Comparison (D a) (J)) := by
  obtain ⟨c,hc,⟨r⟩⟩ := a.property.1.exists_comap f
  exact ⟨⟨c,hc,fun Z W X Y =>
    r.pentagon W X Y Z (a.property.2 ((J).obj Z) ((J).obj W) ((J).obj X) ((J).obj Y))⟩,⟨r⟩⟩


/-- The same tensorator works after twisting both associators. -/
def comapTwist (v : (D b).Comparison (D a) (J)) {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) :
    (D (b.twist (hz.comap f))).Comparison (D (a.twist hz)) (J) where
  μ := v.μ
  natural := v.natural
  assoc X Y Z := by
    rw [twist_val, twist_val, P.scale_α, (Q).scale_α,
      TensorReassociation.GradedStructure.rescale_α, TensorReassociation.GradedStructure.rescale_α,
      (J).map_units_smul, Linear.comp_units_smul, Linear.comp_units_smul, Linear.units_smul_comp]
    exact congrArg (z (f X.degree) (f Y.degree) (f Z.degree) • ·) (v.assoc X Y Z)

/-- Restriction in coordinates at a pair of corresponding associators. -/
def comapClasses (x : Classes P) : Classes (Q) :=
  b.classification.symm (scalarPullback kˣ f 3 (a.classification x))

theorem comapClasses_twist {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) :
    comapClasses f a b (classOf (a.twist hz)) = classOf (b.twist (hz.comap f)) := by
  apply b.classification.injective
  rw [comapClasses,Equiv.apply_symm_apply,classification_twist,classification_twist,
    classification_self,classification_self,zero_add,zero_add,hz.pullback_class]

/-- Every class is represented by a genuine comparison with the chosen
tensorator, even when the group homomorphism is not injective. -/
theorem comapClasses_realized (r : (D b).Comparison (D a) (J)) (x : Classes P) :
    ∃ (a' : P.CoherentReassociation) (b' : (Q).CoherentReassociation)
      (r' : (D b').Comparison (D a') (J)),
      classOf a' = x ∧ classOf b' = comapClasses f a b x ∧ r'.μ = r.μ := by
  obtain ⟨z,hz,e⟩ := exists_associatorCocycle_of_class (a.classification x)
  have t : classOf (a.twist hz) = x := by
    apply a.classification.injective
    rw [classification_twist,classification_self,zero_add,e]
  exact ⟨_,_,comapTwist f a b r hz,t,by rw [← t,comapClasses_twist],rfl⟩

/-- The induced map on torsors lies over restriction of third cohomology. -/
theorem comapClasses_vadd (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3)
    (x : Classes P) :
    letI := a.torsor
    letI := b.torsor
    comapClasses f a b (ξ +ᵥ x) = scalarPullback kˣ f 3 ξ +ᵥ comapClasses f a b x := by
  let := a.torsor
  let := b.torsor
  obtain ⟨z,hz,rfl⟩ := exists_associatorCocycle_of_class ξ
  induction x using Quotient.inductionOn with
  | _ c =>
    change comapClasses f a b (hz.cohomologyClass +ᵥ classOf c) =
      scalarPullback kˣ f 3 hz.cohomologyClass +ᵥ comapClasses f a b (classOf c)
    obtain ⟨d,e⟩ : ∃ d, classOf d = comapClasses f a b (classOf c) :=
      Quotient.exists_rep _
    rw [a.vadd_mk, hz.pullback_class, ← e, b.vadd_mk]
    have h := congrArg b.classification e
    rw [comapClasses,Equiv.apply_symm_apply] at h
    apply b.classification.injective
    rw [comapClasses,Equiv.apply_symm_apply,classification_twist,classification_twist,h,
      map_add,hz.pullback_class]

end CatLib.PicardMultiplication.CoherentReassociation
