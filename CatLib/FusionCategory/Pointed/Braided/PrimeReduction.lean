/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:35:41 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Braided.MarkedComparison
public import CatLib.TensorCategory.Deequivariantization.FreeOrbits
public import CatLib.TensorCategory.Deequivariantization.Prime
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
import CatLib.FusionCategory.Pointed.UnitCount

/-! # Recognition by a pointed quotient of prime index

Suppose the entire pointed part is transparent Tannakian of prime order
and every other simple has that dimension. Once the quotient is pointed,
its degree group carries an isometric action free outside the identity.
Identifying these finite data suffices to identify the original category.
We keep the actual quotient and its functor in the conclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding.IsometricAction
open CategoryTheory MonoidalCategory AbelianThreeCocycle
open CategoricalGroupAction Deequivariantization ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

universe w v u
variable {G H : Type} [Group G] [Fintype G] [CommGroup H] [Fintype H]
    {T : Type*} {c : T → cocycles H ℂˣ} (K : ∀ t, IsometricAction G (c t))

/-- Every free isometric action on a group of this order admits a marking
by one of the displayed models, with its form and action simultaneously. -/
def MarksFreeActions : Prop :=
  ∀ {A : Type w} [CommGroup A] [Finite A] (ρ : G →* MulAut A) (Q : PreMetricForm ℂ A),
    Nat.card A = Nat.card H → (∀ g a, a ≠ 1 → ρ g a = a → g = 1) →
    (∀ g a, Q.q (ρ g a) = Q.q a) →
    ∃ (t : T) (e : H ≃* A), (∀ a, Q.q (e a) = (c t).val.2 a a) ∧
      ∀ g a, ρ g (e a) = e ((K t).onDegrees g a)

variable {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C]
    (dims : ∀ i : SimpleClass C, ¬ IsTensorInvertible i.rep → fusionFPDim ℂ i.rep = Nat.card G)

include dims

/-- Recognition for any given braided quotient by the pointed part. -/
theorem quotient_model {D : Type w} [Category* D] [BraidedFusionCategory ℂ D]
    {J : C ⥤ D} [J.Braided] [J.Additive] (dom : IsDominant J) (r : Recovered ℂ G J)
    (ker : ∀ i : SimpleClass C, IsTensorInvertible i.rep → IsSumOfTensorUnits (J.obj i.rep))
    (d : fusionGlobalFPDim (C := D) ℂ = Nat.card H) (pt : IsPointedTensorCategory (C := D))
    (marks : MarksFreeActions.{w} K) :
    ∃ t, Nonempty (LinearBraidedEquivalence ℂ D (RibbonModel (c t))) ∧
      Nonempty (LinearBraidedEquivalence ℂ C (K t).Model) := by
  let := SimpleClass.fintype ℂ D
  obtain ⟨act,tensor,braid,E,free,_⟩ := r.free_orbits dom pt
    (fun i ne => dims i (fun hi => ne (ker i hi)))
  let := PointedFusionCategory.ofExisting ℂ D pt
  let := finiteUnits ℂ D
  have card : Nat.card (Skeleton D)ˣ = Nat.card H := by
    exact_mod_cast ((pointed_iff_card_units ℂ).mp pt).trans d
  obtain ⟨t,f,hf,u⟩ := marks (unitAction ℂ G D) (fusionForm ℂ D) card
    (unitAction_free ℂ G D free) (unitAction_isometry ℂ G D)
  obtain ⟨M⟩ := (K t).comparison_units f hf u
  exact ⟨t,equivalent_of_form (c t) f hf,⟨E.trans M.symm⟩⟩

/-- De-equivariantize, identify the form and degree action, then lift
the marking back to a braided equivalence. -/
theorem prime_reduction [Fintype (SimpleClass C)] (prime : (Nat.card G).Prime)
    (central : invertibles ℂ C ≤ centralizerClasses ℂ (⊤ : ObjectProperty C))
    (tan : (invertibles ℂ C).Tannakian) (mass : (invertibles ℂ C).fpDim = Nat.card G)
    (total : fusionGlobalFPDim (C := C) ℂ / Nat.card G = Nat.card H)
    (pt : ∀ {D : Type (max u v)} [Category.{v} D] [BraidedFusionCategory ℂ D]
      (J : C ⥤ D) [J.Braided] [J.Additive], IsDominant J →
      fusionGlobalFPDim (C := D) ℂ = Nat.card H → IsPointedTensorCategory (C := D))
    (marks : MarksFreeActions.{max u v} K) :
    ∃ (t : T) (D : Type (max u v)) (_ : Category.{v} D) (_ : BraidedFusionCategory ℂ D)
      (J : C ⥤ D) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear ℂ) (_ : J.Faithful),
      IsDominant J ∧ Recovered ℂ G J ∧
      (∀ X, pointedSubcategory X → IsSumOfTensorUnits (J.obj X)) ∧
      Nonempty (LinearBraidedEquivalence ℂ D (RibbonModel (c t))) ∧
      Nonempty (LinearBraidedEquivalence ℂ C (K t).Model) := by
  obtain ⟨D,cat,fus,J,br,a,l,f,dom,r,k,m⟩ :=
    prime_quotient G prime (invertibles ℂ C) central tan mass
  have d := m.trans total
  obtain ⟨t,p,q⟩ := quotient_model K dims dom r
    (fun i hi => k _ (((invertibles ℂ C).simple_rep i).mpr hi)) d (pt J dom d) marks
  rw [invertibles_property] at k
  exact ⟨t,D,cat,fus,J,br,a,l,f,dom,r,k,p,q⟩

end CatLib.PointedBraiding.IsometricAction
