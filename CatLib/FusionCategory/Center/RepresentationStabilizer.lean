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
variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]
variable {G : Type} [Group G] [Fintype G]
namespace TwistedGradedVec
open BraidedAutEquivClass
open SubgroupDatum
local notation "V" => Untwisted 𝕜 G
local notation "Z" => Center (Untwisted 𝕜 G)
local notation "A" => BraidedAutEquivClass 𝕜 (Center (Untwisted 𝕜 G))
local notation "Sub" => ClosedSimpleClasses 𝕜 (Center (Untwisted 𝕜 G))
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := 𝕜) G)
local notation "L" => canonicalAlgebra 𝕜 (Untwisted 𝕜 G)

omit [CharZero 𝕜] in
theorem canonicalMultiplicity (G : Type) [Group G] [Fintype G] :
    Module.finrank 𝕜 ((canonicalAlgebra 𝕜 (Untwisted 𝕜 G)).X.1 ⟶ 𝟙_ (Untwisted 𝕜 G)) =
      Fintype.card G := by
  let := SimpleClass.fintype 𝕜 (Untwisted 𝕜 G)
  let e := adjointHomLinearEquiv 𝕜 (FusionCategory.centralInductionAdjunction 𝕜 (Untwisted 𝕜 G))
    (canonicalAlgebra 𝕜 (Untwisted 𝕜 G)).X (𝟙_ (Untwisted 𝕜 G))
  exact e.finrank_eq.symm.trans ((inducedUnit_end_finrank_over 𝕜 (C := Untwisted 𝕜 G)).trans
    (Fintype.card_congr (degreeClasses (trivialTwist 𝕜 G))).symm)

theorem canonicalCopy_multiplicity (X : Z) (w : (S₀).property X) :
    (Module.finrank 𝕜 (X.1 ⟶ 𝟙_ V) : ℝ) = fusionFPDim 𝕜 X := by
  let := symmetricFusionStructure 𝕜 G
  let := SimpleClass.fintype 𝕜 (V)
  let γ := lineGrading (trivialTwist 𝕜 G)
  have sur : γ.IsFaithful := (degreeClasses (trivialTwist 𝕜 G)).symm.surjective
  let F := γ.representationFunctor
  let ff := γ.representationFullyFaithful sur
  obtain ⟨U,⟨e⟩⟩ := (FusionImage.property 𝕜 F ff X).mp w
  let i := (Center.forget V).mapIso e
  have d : Module.finrank 𝕜 (X.1 ⟶ 𝟙_ V) = Module.finrank 𝕜 U := by
    let : Simple (𝟙_ V) := FusionCategory.simpleUnit 𝕜
    refine (Linear.homCongr 𝕜 i.symm (Iso.refl (𝟙_ V))).finrank_eq.trans ?_
    refine (FiniteCopower.homEquiv 𝕜 U (𝟙_ V) (𝟙_ V)).finrank_eq.trans ?_
    rw [Module.finrank_linearMap,finrank_endomorphism_simple_eq_one 𝕜,mul_one]
  rw [d,← fusionFPDim_iso 𝕜 e,fusionFPDim_map 𝕜 F (fun Y W => (Functor.Monoidal.μIso F Y W).symm)
    (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank]

theorem canonicalCopy_algebra (T : Mon Z) (lt : IsLagrangianAlgebra 𝕜 T.X)
    (w : (S₀).property T.X) : Nonempty (T ≅ L) := by
  let := SimpleClass.fintype 𝕜 (V)
  let := SimpleClass.fintype 𝕜 (Z)
  have e := lt.2
  rw [← canonicalCopy_multiplicity _ w,globalFPDim_center,TwistedGradedVec.globalFPDim] at e
  refine regularLagrangian_unique (trivialTwist 𝕜 G) ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    T (L) lt (canonicalAlgebra_lagrangian 𝕜 (V)) ?_ (canonicalMultiplicity (𝕜 := 𝕜) G).ge
  exact_mod_cast (show (Fintype.card G : ℝ) ≤ Module.finrank 𝕜 (T.X.1 ⟶ 𝟙_ V) by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank 𝕜 (T.X.1 ⟶ 𝟙_ V))])

theorem canonicalCopy_support (G : Type) [Group G] [Fintype G] :
    (canonicalCopy (𝕜 := 𝕜) G).val.property (canonicalAlgebra 𝕜 (Untwisted 𝕜 G)).X ∧
    ∀ (X : Center (Untwisted 𝕜 G)) [Simple X], (canonicalCopy (𝕜 := 𝕜) G).val.property X ↔
      0 < Module.finrank 𝕜 (X ⟶ (canonicalAlgebra 𝕜 (Untwisted 𝕜 G)).X) := by
  obtain ⟨F,br,add,tens,full,lag,t⟩ := (canonicalCopy (𝕜 := 𝕜) G).property.presentation
  let T := Deequivariantization.algebra F
  have w : (canonicalCopy (𝕜 := 𝕜) G).val.property T.X :=
    (t _).mpr ⟨functions 𝕜 G,⟨Iso.refl _⟩⟩
  obtain ⟨e⟩ := canonicalCopy_algebra T
    (Deequivariantization.representationAlgebra_lagrangian F (isMugerNondegenerate_center 𝕜) lag) w
  let i := (Mon.forget _).mapIso e
  refine ⟨(canonicalCopy (𝕜 := 𝕜) G).val.property.prop_of_iso i w,fun X _ => ?_⟩
  exact (t X).trans ((Deequivariantization.simple_image_iff_functions F X).trans
    (iff_of_eq (congrArg (fun m : ℕ => 0 < m) (Linear.homCongr 𝕜 (Iso.refl X) i).finrank_eq)))

/-- The stabilizers of the distinguished point and the canonical algebra coincide. -/
theorem mem_stabilizer_iff (E : LinearBraidedEquivalence 𝕜 Z Z) :
    of E ∈ MulAction.stabilizer (A) (S₀) ↔ Nonempty (transportedAlgebra E ≅ L) := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    exact canonicalCopy_algebra _ (transportedAlgebra_lagrangian E)
      (((smul_eq_iff E _ _).mp h _).mp (canonicalCopy_support (𝕜 := 𝕜) G).1)
  · rintro ⟨e⟩
    apply (smul_eq_iff_simple E _ _).mpr
    intro X _
    let := simple_obj E.equiv.functor X
    rw [(canonicalCopy_support (𝕜 := 𝕜) G).2 X,(canonicalCopy_support (𝕜 := 𝕜) G).2 (E.equiv.functor.obj X)]
    let j := LinearEquiv.ofBijective (E.equiv.functor.mapLinearMap 𝕜 (X := X) (Y := (L).X))
      (E.equiv.fullyFaithfulFunctor.map_bijective _ _)
    exact iff_of_eq (congrArg (fun m : ℕ => 0 < m)
      (j.finrank_eq.trans (Linear.homCongr 𝕜 (Iso.refl _) ((Mon.forget _).mapIso e)).finrank_eq))

/-- The geometric part of Corollary 7.8. -/
theorem grassmannian_subsingleton
    (noab : ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H = ⊥) :
    Subsingleton (grassmannian (𝕜 := 𝕜) G) := by
  let h := trivialTwist 𝕜 G
  let e := DoubleTriple.lagrangianClassification h ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have aux (P : DoubleTriple (fun _ _ _ : G => (1 : 𝕜ˣ))) (p : P.Alternating) :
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
  have s : Subsingleton {P : DoubleTriple (fun _ _ _ : G => (1 : 𝕜ˣ)) // P.Alternating} := by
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
  have s := (canonicalCopy (𝕜 := 𝕜) G).property
  exact congrArg Subtype.val ((grassmannian_subsingleton (𝕜 := 𝕜) noab).elim
    ⟨a • (S₀),(s.smul a).lagrangian⟩ ⟨S₀,s.lagrangian⟩)

end TwistedGradedVec
end CatLib
