/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:11:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.LagrangianGrassmannian
public import CatLib.FusionCategory.Center.InducedUnitRank
public import CatLib.FusionCategory.Center.LagrangianTransport
public import CatLib.Models.GradedVec.Twist.RegularLagrangian

/-! # The stabilizer of Rep(G) fixes the canonical algebra -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec FiniteGroupRepresentations
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
  TwistedGradedVec.braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {G : Type} [Group G] [Fintype G]
namespace TwistedGradedVec
open BraidedAutEquivClass
open SubgroupDatum
local notation "V" => Untwisted ℂ G
local notation "Z" => Center (Untwisted ℂ G)
local notation "A" => BraidedAutEquivClass ℂ (Center (Untwisted ℂ G))
local notation "Sub" => ClosedSimpleClasses ℂ (Center (Untwisted ℂ G))
local notation "S₀" => Subtype.val (canonicalCopy G)
local notation "L" => canonicalAlgebra ℂ (Untwisted ℂ G)

theorem canonicalMultiplicity (G : Type) [Group G] [Fintype G] :
    Module.finrank ℂ ((canonicalAlgebra ℂ (Untwisted ℂ G)).X.1 ⟶ 𝟙_ (Untwisted ℂ G)) =
      Fintype.card G := by
  let := SimpleClass.fintype ℂ (Untwisted ℂ G)
  let e := adjointHomLinearEquiv ℂ (FusionCategory.centralInductionAdjunction ℂ (Untwisted ℂ G))
    (canonicalAlgebra ℂ (Untwisted ℂ G)).X (𝟙_ (Untwisted ℂ G))
  exact e.finrank_eq.symm.trans ((inducedUnit_end_finrank_over ℂ (C := Untwisted ℂ G)).trans
    (Fintype.card_congr (degreeClasses (trivialTwist ℂ G))).symm)

theorem canonicalCopy_multiplicity (X : Z) (w : (S₀).property X) :
    (Module.finrank ℂ (X.1 ⟶ 𝟙_ V) : ℝ) = fusionFPDim ℂ X := by
  let := symmetricFusionStructure ℂ G
  let := SimpleClass.fintype ℂ (V)
  let γ := lineGrading (trivialTwist ℂ G)
  have sur : γ.IsFaithful := (degreeClasses (trivialTwist ℂ G)).symm.surjective
  let F := γ.representationFunctor
  let ff := γ.representationFullyFaithful sur
  obtain ⟨U,⟨e⟩⟩ := (FusionImage.property ℂ F ff X).mp w
  let i := (Center.forget V).mapIso e
  have d : Module.finrank ℂ (X.1 ⟶ 𝟙_ V) = Module.finrank ℂ U := by
    let : Simple (𝟙_ V) := FusionCategory.simpleUnit ℂ
    refine (Linear.homCongr ℂ i.symm (Iso.refl (𝟙_ V))).finrank_eq.trans ?_
    refine (FiniteCopower.homEquiv ℂ U (𝟙_ V) (𝟙_ V)).finrank_eq.trans ?_
    rw [Module.finrank_linearMap,finrank_endomorphism_simple_eq_one ℂ,mul_one]
  rw [d,← fusionFPDim_iso ℂ e,fusionFPDim_map ℂ F (fun Y W => (Functor.Monoidal.μIso F Y W).symm)
    (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank]

theorem canonicalCopy_algebra (T : Mon Z) (lt : IsLagrangianAlgebra ℂ T.X)
    (w : (S₀).property T.X) : Nonempty (T ≅ L) := by
  let := SimpleClass.fintype ℂ (V)
  let := SimpleClass.fintype ℂ (Z)
  have e := lt.2
  rw [← canonicalCopy_multiplicity _ w,globalFPDim_center,TwistedGradedVec.globalFPDim] at e
  refine regularLagrangian_unique (trivialTwist ℂ G) ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    T (L) lt (canonicalAlgebra_lagrangian ℂ (V)) ?_ (canonicalMultiplicity G).ge
  exact_mod_cast (show (Fintype.card G : ℝ) ≤ Module.finrank ℂ (T.X.1 ⟶ 𝟙_ V) by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ (T.X.1 ⟶ 𝟙_ V))])

theorem canonicalCopy_support (G : Type) [Group G] [Fintype G] :
    (canonicalCopy G).val.property (canonicalAlgebra ℂ (Untwisted ℂ G)).X ∧
    ∀ (X : Center (Untwisted ℂ G)) [Simple X], (canonicalCopy G).val.property X ↔
      0 < Module.finrank ℂ (X ⟶ (canonicalAlgebra ℂ (Untwisted ℂ G)).X) := by
  obtain ⟨F,br,add,tens,full,lag,t⟩ := (canonicalCopy G).property.presentation
  let T := Deequivariantization.algebra F
  have w : (canonicalCopy G).val.property T.X :=
    (t _).mpr ⟨functions ℂ G,⟨Iso.refl _⟩⟩
  obtain ⟨e⟩ := canonicalCopy_algebra T
    (Deequivariantization.representationAlgebra_lagrangian F (isMugerNondegenerate_center ℂ) lag) w
  let i := (Mon.forget _).mapIso e
  refine ⟨(canonicalCopy G).val.property.prop_of_iso i w,fun X _ => ?_⟩
  exact (t X).trans ((Deequivariantization.simple_image_iff_functions F X).trans
    (iff_of_eq (congrArg (fun m : ℕ => 0 < m) (Linear.homCongr ℂ (Iso.refl X) i).finrank_eq)))

/-- The stabilizers of the distinguished point and the canonical algebra coincide. -/
theorem mem_stabilizer_iff (E : LinearBraidedEquivalence ℂ Z Z) :
    of E ∈ MulAction.stabilizer (A) (S₀) ↔ Nonempty (transportedAlgebra E ≅ L) := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    exact canonicalCopy_algebra _ (transportedAlgebra_lagrangian E)
      (((smul_eq_iff E _ _).mp h _).mp (canonicalCopy_support G).1)
  · rintro ⟨e⟩
    apply (smul_eq_iff_simple E _ _).mpr
    intro X _
    let := simple_obj E.equiv.functor X
    rw [(canonicalCopy_support G).2 X,(canonicalCopy_support G).2 (E.equiv.functor.obj X)]
    let j := LinearEquiv.ofBijective (E.equiv.functor.mapLinearMap ℂ (X := X) (Y := (L).X))
      (E.equiv.fullyFaithfulFunctor.map_bijective _ _)
    exact iff_of_eq (congrArg (fun m : ℕ => 0 < m)
      (j.finrank_eq.trans (Linear.homCongr ℂ (Iso.refl _) ((Mon.forget _).mapIso e)).finrank_eq))

/-- The geometric part of Corollary 7.8. -/
theorem grassmannian_subsingleton
    (noab : ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H = ⊥) :
    Subsingleton (grassmannian G) := by
  let h := trivialTwist ℂ G
  let e := DoubleTriple.lagrangianClassification h ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have aux (P : DoubleTriple (fun _ _ _ : G => (1 : ℂˣ))) (p : P.Alternating) :
      P.K = ⊥ ∧ P.H = ⊥ ∧ P.B = fun _ _ => 1 := by
    have kh : P.K = P.H := congrArg DoubleTriple.H p.1
    have b := noab P.K P.normalK (isMulCommutative_iff.mpr fun a b =>
      Subtype.ext (P.commute a.property (kh ▸ b.property)))
    refine ⟨b,kh.symm.trans b,?_⟩
    funext a c
    by_cases w : a ∈ P.K ∧ c ∈ P.H
    · have u : a = 1 := Subgroup.mem_bot.mp (b ▸ w.1)
      have v : c = 1 := Subgroup.mem_bot.mp ((kh.symm.trans b) ▸ w.2)
      rw [u,v]
      exact p.2 _ P.K.one_mem
    · exact P.outside w
  have s : Subsingleton {P : DoubleTriple (fun _ _ _ : G => (1 : ℂˣ)) // P.Alternating} := by
    constructor
    rintro ⟨P,p⟩ ⟨Q,q⟩
    obtain ⟨a,b,c⟩ := aux P p
    obtain ⟨d,f,g⟩ := aux Q q
    exact Subtype.ext (DoubleTriple.ext (a.trans d.symm) (b.trans f.symm) (c.trans g.symm))
  exact e.symm.injective.subsingleton

theorem stabilizer_eq_top
    (noab : ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H = ⊥) :
    MulAction.stabilizer (A) (S₀) = ⊤ := by
  apply top_unique
  intro a _
  have s := (canonicalCopy G).property
  exact congrArg Subtype.val ((grassmannian_subsingleton noab).elim
    ⟨a • (S₀),(s.smul a).lagrangian⟩ ⟨S₀,s.lagrangian⟩)

end TwistedGradedVec
end CatLib
