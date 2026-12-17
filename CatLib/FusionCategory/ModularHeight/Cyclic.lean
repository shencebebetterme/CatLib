/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:54:21 +08:00
-/
module

public import CatLib.GroupTheory.CyclicMetricCoset
public import CatLib.Models.GradedVec.Twist.PointedRibbon
public import CatLib.FusionCategory.Pointed.GroupTheoretical
public import CatLib.FusionCategory.Witt.CenterPositivity

/-! # The regular connected étale algebra for the negative cyclic metric group -/

@[expose] public section
noncomputable section
namespace CatLib.CyclicMetric
open CategoryTheory MonoidalCategory AbelianThreeCocycle FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1400000

variable (N : ℕ) [NeZero N]
local notation "v" => cocycle N

abbrev Ambient := RibbonModel (v)

abbrev braidedFusion : BraidedFusionCategory ℂ (Ambient N) :=
  BraidedFusionCategory.ofExisting ℂ (Ambient N)

attribute [local instance] braidedFusion

theorem positive : PositiveRibbon (RibbonModel.ribbon (v)) := by
  apply (positiveRibbon_iff _).mpr
  intro i
  refine ⟨1,one_pos,?_⟩
  rw [Complex.ofReal_one]
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension]
  exact RibbonModel.dimension (v) i.rep

theorem trivialCochain :
    IsSubgroupAlgebraCochain (v).val.1 (L N) (fun _ _ => 1) := by
  intro a b c
  rw [associator_trivial N a.property]
  simp

/-- The regular algebra supported on the multiples of `4N`. -/
def regular : Mon (Ambient N) :=
  GradedVec.SubgroupAlgebra.algebra (L N) (Set.toFinite _) (fun _ _ => 1)
    (trivialCochain N) (Laws.pentagon (v).property)

local notation "R" => Mon.X (regular N)

section
open GradedVec GradedVec.SubgroupAlgebra
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive

theorem commutative : IsCommMonObj R := by
  constructor
  apply ObjectProperty.hom_ext
  apply homogeneousTensor_ext
  intro a b x y
  let V := (supportedLines ℂ (L N : Set (G N)) (Set.toFinite _)).obj
  let ψ : L N → L N → ℂˣ := fun _ _ => 1
  change (multiplication (L N) (Set.toFinite _) ψ).app ⟨a*b⟩
    ((GradedVec.crossing (v).val.2 V V).app _ (pureTensor V V rfl x y)) =
    (multiplication (L N) (Set.toFinite _) ψ).app _ (pureTensor V V rfl x y)
  rw [crossing_pure, map_smul]
  by_cases ha : a ∈ L N
  · by_cases hb : b ∈ L N
    · rw [crossing_trivial N ha hb, Units.val_one, one_smul]
      funext t
      rw [multiplication_apply _ _ _ hb ha, multiplication_apply _ _ _ ha hb]
      simp [ψ, mul_comm]
    · simp [off_zero (L N) (Set.toFinite _) hb y]
  · simp [off_zero (L N) (Set.toFinite _) ha x]

end

theorem multiplicity (g : G N) :
    Module.finrank ℂ (RibbonModel.line (v) g ⟶ R) = if g ∈ L N then 1 else 0 := by
  exact (GradedVec.fromLineLinearEquiv
    (GradedVec.supportedLines ℂ (L N) (Set.toFinite _)) g).finrank_eq.trans
    (GradedVec.supportedLines_finrank ℂ (L N) (Set.toFinite _) g)

theorem connected : IsConnectedEtaleAlgebraObject ℂ R := by
  refine ⟨⟨commutative N, GroupTheoreticalCategory.separable
    (Laws.pentagon (v).property) (L N) _ (trivialCochain N)⟩, ?_⟩
  let e : RibbonModel.line (v) 1 ≅ 𝟙_ (Ambient N) :=
    TwistedGradedVec.lineUnitIso _ (Laws.pentagon (v).property)
  rw [(Linear.homCongr ℂ e.symm (Iso.refl R)).finrank_eq, multiplicity]
  simp

theorem norm : Module.finrank ℂ (R ⟶ R) = N := by
  let := Fintype.ofEquiv (G N) (RibbonModel.labels (v))
  have e := hom_finrank_map_eq_sum_simples ℂ (𝟭 (Ambient N)) R R
  change Module.finrank ℂ (R ⟶ R) = ∑ i : SimpleClass (Ambient N),
    Module.finrank ℂ (i.rep ⟶ R) * Module.finrank ℂ (R ⟶ i.rep) at e
  rw [e, ← Equiv.sum_comp (RibbonModel.labels (v))]
  calc
    _ = ∑ g : G N, if g ∈ L N then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro g _
      let i := RibbonModel.labels (v) g
      let e : i.rep ≅ RibbonModel.line (v) g := SimpleClass.repOfIso _
      rw [← simple_hom_finrank_swap ℂ i.rep R,
        (Linear.homCongr ℂ e (Iso.refl R)).finrank_eq, multiplicity]
      split <;> simp
    _ = Nat.card (L N) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ L N)]
      simp [Nat.card_eq_fintype_card]
    _ = N := card_L N

end CatLib.CyclicMetric
