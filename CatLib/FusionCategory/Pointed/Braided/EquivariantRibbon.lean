/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:33:34 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Braided.IsometricAction
public import CatLib.TensorCategory.Equivariantization.PositiveRibbon
import CatLib.FusionCategory.Dimension.MoritaIntegrality
import CatLib.FusionCategory.Pointed.Rank
import CatLib.TensorCategory.Equivariantization.InductionSimple
import CatLib.TensorCategory.SimpleGroup.Laws

/-! # Dimensions and twists for lifted isometric actions

The positive ribbon on the pointed model descends to its equivariantization.
Every degree occurs in an induced object with its prescribed scalar twist.
Consequently any braided equivalence of the equivariantizations preserves
the set of values of the two quadratic forms, without chosen markings.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding.IsometricAction
open CategoryTheory MonoidalCategory Limits AbelianThreeCocycle FusionCenter
open CategoricalGroupAction EquivariantObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

variable {G : Type*} [Group G] [Fintype G] {H : Type} [CommGroup H] [Fintype H]
  {v : cocycles H ℂˣ} (K : IsometricAction G v)

/-- The orbit sum of a line, with its canonical equivariance. -/
def induced (a : H) : K.Model :=
  letI := K.lift.action
  (induction G (RibbonModel v)).obj (RibbonModel.line v a)

theorem simple_induced (a : H) (h : ∀ g, K.onDegrees g a = a → g = 1) :
    Simple (K.induced a) := by
  let := K.lift.action
  let := K.lift.tensor
  apply simple_induction_of_free ℂ G (RibbonModel.line v a)
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨i⟩ := (mem_simpleStabilizer_iff G (RibbonModel.line v a) g).mp hg
  exact h g ((line_groupOfSimples v).eq_of_iso ((K.acts g a).some.symm ≪≫ i))

theorem induced_dimension (a : H) : fusionFPDim ℂ (K.induced a) = Fintype.card G := by
  let := K.lift.action
  let := K.lift.tensor
  have one : fusionFPDim ℂ (RibbonModel.line v a) = 1 := by
    rw [← fusionFPDim_iso ℂ (SimpleClass.repOfIso (RibbonModel.line v a))]
    exact fusionFPDim_rep_of_invertible ℂ _ ((line_groupOfSimples v).isPointed _ inferInstance)
  exact (fpDim_induction ℂ G (RibbonModel.line v a)).trans (by rw [one,mul_one])

theorem model_dimension :
    fusionGlobalFPDim (C := K.Model) ℂ = (Fintype.card G : ℝ) * (Nat.card H : ℝ) := by
  let := K.lift.action
  let := K.lift.tensor
  rw [show fusionGlobalFPDim (C := K.Model) ℂ = _ from globalFPDim ℂ G (RibbonModel v)]
  let e := RibbonModel.labels v
  have one (a : H) := fusionFPDim_rep_of_invertible ℂ (e a)
    ((line_groupOfSimples v).isPointed _ inferInstance)
  rw [fusionGlobalFPDim_numbering ℂ e]
  simp only [one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]

theorem model_integral : IsIntegralFusion (C := K.Model) ℂ := by
  let := K.lift.action
  let := K.lift.tensor
  change IsIntegralFusion (C := EquivariantObject G (RibbonModel v)) ℂ
  intro X
  rw [← fpDim_forget]
  exact integral_of_pointed ℂ (line_groupOfSimples v).isPointed _

theorem positive_base (v : cocycles H ℂˣ) :
    letI := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
    PositiveRibbon (RibbonModel.ribbon v) := by
  let := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
  intro i
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension, RibbonModel.dimension,
    fusionFPDim_rep_of_invertible ℂ i ((line_groupOfSimples v).isPointed _ inferInstance),
    Complex.ofReal_one]

/-- The positive ribbon inherited from the pointed category. -/
def ribbon : RibbonStructure K.Model := by
  let := K.lift.action
  let := K.lift.tensor
  let := K.lift.braided
  let := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
  exact inducedRibbon G (positive_base v)

theorem positive : PositiveRibbon K.ribbon := by
  let := K.lift.action
  let := K.lift.tensor
  let := K.lift.braided
  let := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
  exact positive_inducedRibbon G (positive_base v)

theorem induced_twist (a : H) :
    K.ribbon.θ.hom.app (K.induced a) = (v.val.2 a a : ℂ) • 𝟙 _ := by
  let := K.lift.action
  let := K.lift.tensor
  let := K.lift.braided
  let := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
  exact induction_twist G (positive_base v) _ (RibbonModel.twist_line v a)

/-- A nonzero object with scalar twist detects the twist of a degree. -/
theorem spin_of_scalar (X : K.Model) (hn : 𝟙 X ≠ 0) {z : ℂ}
    (h : K.ribbon.θ.hom.app X = z • 𝟙 X) : ∃ a : H, (v.val.2 a a : ℂ) = z := by
  let := K.lift.action
  let := K.lift.tensor
  let := K.lift.braided
  let := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
  let U := forget G (RibbonModel v)
  have nz : 𝟙 (U.obj X) ≠ 0 := fun e => hn (U.map_injective
    ((U.map_id X).trans (e.trans (U.map_zero X X).symm)))
  have eq : (RibbonModel.ribbon v).θ.hom.app (U.obj X) = z • 𝟙 (U.obj X) := by
    change U.map (K.ribbon.θ.hom.app X) = _
    rw [h,Functor.map_smul]
    exact congrArg (z • ·) (U.map_id X)
  have := AdmitsFusion.ofExisting ℂ (RibbonModel v)
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := RibbonModel v)
  obtain ⟨S,s,t,_⟩ := HasSimpleBiproducts.exists_simple_retract_comp_ne_zero nz
  obtain ⟨a,⟨j⟩,_⟩ := (line_groupOfSimples v).2.1 S s
  let f : RibbonModel.line v a ⟶ U.obj X := j.inv ≫ t.i
  have nf : f ≠ 0 := by
    intro e
    apply id_nonzero (RibbonModel.line v a)
    calc
      _ = f ≫ t.r ≫ j.hom := by simp [f]
      _ = _ := by rw [e,zero_comp]
  have w := (RibbonModel.ribbon v).θ.hom.naturality f
  change f ≫ (RibbonModel.ribbon v).θ.hom.app (U.obj X) = (RibbonModel.ribbon v).θ.hom.app (RibbonModel.line v a) ≫ f at w
  erw [eq,RibbonModel.twist_line,Linear.smul_comp,Linear.comp_smul,Category.id_comp,
    Category.comp_id] at w
  exact ⟨a,smul_left_injective ℂ nf w.symm⟩

/-- The image of the quadratic form is invariant under braided equivalence. -/
theorem maps_spin {J : Type*} [Group J] [Fintype J] {A : Type} [CommGroup A] [Fintype A]
    {w : cocycles A ℂˣ} (L : IsometricAction J w)
    (E : LinearBraidedEquivalence ℂ K.Model L.Model) (a : H) :
    ∃ b, w.val.2 b b = v.val.2 a a := by
  let F := E.equiv.functor
  have hn : 𝟙 (F.obj (K.induced a)) ≠ 0 := by
    intro e
    have h := F.map_injective ((F.map_id _).trans (e.trans (F.map_zero _ _).symm))
    have hd := fusionFPDim_of_isZero ℂ ((IsZero.iff_id_eq_zero _).mpr h)
    rw [K.induced_dimension] at hd
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hd
  have t := K.positive.map_app L.positive F (Functor.FullyFaithful.ofFullyFaithful _) (K.induced a)
  rw [K.induced_twist,Functor.map_smul,F.map_id] at t
  obtain ⟨b,hb⟩ := L.spin_of_scalar _ hn t.symm
  exact ⟨b,Units.ext hb⟩

end CatLib.PointedBraiding.IsometricAction
