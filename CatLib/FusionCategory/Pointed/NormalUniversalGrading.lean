/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:25:28 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CosetSummands
public import CatLib.FusionCategory.Pointed.NeutralEquivalence
public import CatLib.Models.FiniteGroupRepresentations.UniversalGrading
public import CatLib.FusionCategory.Grading.UniversalExtension

/-! # The universal grading group over a normal subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra MonObj
open DoubleCosetSupport MonoidalLeftAction
open scoped FiniteGroupRepresentations Classical MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ

variable [IsAlgClosed k] [CharZero k] [H.Normal]
  [Fintype (SimpleClass (GroupTheoreticalCategory hω H ψ hψ))]
local notation "π" => QuotientGroup.mk' H
local notation "N" => neutralClasses (hω := hω) (hψ := hψ)
local notation "U" => fusionUniversalGradingGroup k D

attribute [local instance] subgroupOrder ClosedSimpleClasses.fusionCategory

/-- When H is normal, double cosets form the quotient group. -/
def quotientGrading : FusionGrading k D (G ⧸ H) where
  degree i := π (exists_degree i.rep).choose
  mul_degree _ _ _ nz := by
    obtain ⟨x,y,hx,hy,hxy⟩ := degree_mul nz
    exact (coset_eq.mp hxy).symm.trans ((map_mul (π) x y).trans
      (congrArg₂ (· * ·) (coset_eq.mp hx) (coset_eq.mp hy)))

local notation "γ" => quotientGrading (hω := hω) (hψ := hψ)

theorem quotient_neutral : (N).property = (γ).component k D 1 := by
  funext X
  apply propext
  have t (i : SimpleClass D) : (N).mem i ↔ (γ).degree i = 1 :=
    coset_eq.trans (by rw [map_one]; rfl)
  exact ⟨fun h i a => (t i).mp (h i a),fun h i a => (t i).mpr (h i a)⟩

/-- A compatible multiplication on all the graded lines suffices to split
the extension. The projection is the lift of the actual support grading. -/
theorem universal_split_of_extension {φ : (⊤ : Subgroup G) → (⊤ : Subgroup G) → kˣ}
    (hφ : IsSubgroupAlgebraCochain ω ⊤ φ)
    (f : (Alg) ⟶ algebra ⊤ (Set.toFinite _) φ hφ hω) :
    ∃ E : GroupExtension (Subgroup.center H) U (G ⧸ H),
      E.rightHom = (γ).lift _ ∧ Nonempty E.Splitting := by
  obtain ⟨i,d,inv,mul⟩ := coset_summands f
  let := SimpleClass.fintype k (N).Category
  obtain ⟨e,⟨_⟩,_⟩ := neutral_equivalence (hω := hω) (hψ := hψ)
  obtain ⟨z⟩ := FiniteGroupRepresentations.universal_of_equivalence k H e
  refine (N).split_extension (γ) quotient_neutral z (fun g => (i g).rep) inv ?_ mul
  intro g
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H g
  exact ((γ).component_simple_rep _ _).mpr (coset_eq.mp ((degree_iff _ x).mpr (d x)))

variable (k) (H)
omit [Finite G] [IsAlgClosed k] [CharZero k] in
theorem trivialAssociator : IsAssociatorCocycle (fun _ _ _ : G => (1 : kˣ)) := by
  intro a b c d
  simp

omit [Finite G] [IsAlgClosed k] [CharZero k] [H.Normal] in
theorem trivialCochain : IsSubgroupAlgebraCochain (fun _ _ _ : G => (1 : kˣ)) H
    (fun _ _ => 1) := by
  intro a b c
  simp

abbrev untwisted := GroupTheoreticalCategory (trivialAssociator k (G := G)) H _ (trivialCochain k H)
variable [Fintype (SimpleClass (untwisted k H))]

/-- Gelaki–Naidu, Proposition 6.3. -/
theorem universal_split :
    ∃ E : GroupExtension (Subgroup.center H) (fusionUniversalGradingGroup k (untwisted k H)) (G ⧸ H),
      E.rightHom = (quotientGrading (hω := trivialAssociator k) (hψ := trivialCochain k H)).lift _ ∧
      Nonempty E.Splitting :=
  universal_split_of_extension (trivialCochain k ⊤)
    (GradedVec.SubgroupAlgebra.inclusion le_top (trivialAssociator k) (trivialCochain k H)
      (trivialCochain k ⊤) (fun _ _ => rfl))

theorem universal_semidirect :
    ∃ a : (G ⧸ H) →* MulAut (Subgroup.center H),
      Nonempty (fusionUniversalGradingGroup k (untwisted k H) ≃*
        SemidirectProduct (Subgroup.center H) (G ⧸ H) a) := by
  obtain ⟨_,_,⟨s⟩⟩ := universal_split k H
  exact ⟨s.conjAct,⟨s.semidirectProductMulEquiv.symm⟩⟩

end CatLib.GroupTheoreticalCategory
