/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:18:37 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.TripleMorita
public import CatLib.FusionCategory.Center.TransverseEquivalence
public import CatLib.FusionCategory.Center.BraidingEquiv
public import CatLib.FusionCategory.Center.EquivalentDimensions
public import CatLib.Models.GradedVec.Twist.TripleDimension
public import Mathlib.GroupTheory.Subgroup.Simple

/-! # Braidings on group-theoretical categories

Nikshych, §5, with general normalized associator and right conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open GroupIndicator.SubgroupMaps
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical
open FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {G k : Type} [Group G] [Field k] [Fintype G] [IsAlgClosed k] [CharZero k] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} (n : IsNormalizedAssociator ω) (P : SubgroupDatum h)
    (X : Center (TwistedGradedVec ω h))
local notation "R" => Bimod.regular P.alg
local notation "I" => 𝟙_ (Center (TwistedGradedVec ω h))
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
attribute [local instance] centerRigid FusionCategory.center Abelian.hasFiniteBiproducts
local notation "D" => GroupTheoreticalCategory h P.H P.ψ P.law
local notation "E" => GroupTheoreticalCategory.centerEquivalence h P.H P.ψ P.law
set_option synthInstance.maxSize 4096

attribute [local instance] braidedFusionCenter

/-- The classification in the center of the actual subgroup bimodule category. -/
def centerTriples : DoubleTriple ω ≃ ClosedSimpleClasses k (Center (D)) :=
  (DoubleTriple.centerSubcategoryClassification h n).trans
    (ClosedSimpleClasses.comapEquivalence k (E).equiv).toEquiv

theorem triple_transversal [Fintype (SimpleClass (GroupTheoreticalCategory h P.H P.ψ P.law))]
    (T : DoubleTriple ω) :
    Transversal k (centerTriples n P T).property (centralInductionObj k (𝟙_ D)) ↔
      T.H ⊔ P.H = ⊤ ∧ Separates P T := by
  rw [← transverse_iff n]
  change Transversal k (ClosedSimpleClasses.comapEquivalence k (E).equiv
    (T.subcategory h)).property _ ↔ _
  rw [transversal_comap_iff,T.subcategory_property h n]
  exact forall_congr' fun X => imp_congr_right fun _ => morita_unit_iff n P X

theorem triple_dimension [Fintype (SimpleClass (Center (GroupTheoreticalCategory h P.H P.ψ P.law)))]
    (T : DoubleTriple ω) :
    (centerTriples n P T).fpDim = fusionGlobalFPDim (C := D) k ↔ Nat.card T.K = Nat.card T.H := by
  let := SimpleClass.fintype k (Center (TwistedGradedVec ω h))
  change (ClosedSimpleClasses.comapEquivalence k (E).equiv (T.subcategory h)).fpDim = _ ↔ _
  rw [ClosedSimpleClasses.fpDim_comapEquivalence,T.subcategory_fpDim h n,
    globalFPDim_of_center_equivalence k (E).equiv,TwistedGradedVec.globalFPDim h,
    ← Nat.card_eq_fintype_card,← T.H.card_mul_index,Nat.cast_mul,
    mul_left_inj' (Nat.cast_ne_zero.mpr T.H.index_ne_zero_of_finite),Nat.cast_inj]

/-- Nikshych, Theorem 5.2. Restricting to ω = 1 gives the paper's theorem.
No simple-label enumeration or auxiliary equivalence is required as input. -/
def braidings : BraidedCategory (D) ≃ {T : DoubleTriple ω // Admissible P T} := by
  let := SimpleClass.fintype k (D)
  let := SimpleClass.fintype k (Center (D))
  refine (braidingEquiv k).trans (Equiv.symm ((centerTriples n P).subtypeEquiv ?_))
  intro T
  change Admissible P T ↔ Transversal k (centerTriples n P T).property
    (centralInductionObj k (𝟙_ D)) ∧ (centerTriples n P T).fpDim = fusionGlobalFPDim (C := D) k
  rw [admissible_iff n,triple_dimension,triple_transversal,transverse_iff n]

include n in
/-- Example 5.3. A nonabelian group with no proper normal supplement to H. -/
theorem no_braiding (nonab : ∃ x y : G, x*y ≠ y*x)
    (supplement : ∀ N : Subgroup G, N.Normal → N ⊔ P.H = ⊤ → N = ⊤) :
    IsEmpty (BraidedCategory (D)) := by
  constructor
  intro b
  obtain ⟨T,l,m,_⟩ := braidings n P b
  obtain ⟨x,y,ne⟩ := nonab
  exact ne (T.commute (by rw [supplement T.K T.normalK l]; trivial)
    (by rw [supplement T.H T.normalH m]; trivial))

include n in
theorem no_braiding_simple [IsSimpleGroup G] (nonab : ∃ x y : G, x*y ≠ y*x) (proper : P.H ≠ ⊤) :
    IsEmpty (BraidedCategory (D)) := by
  refine no_braiding n P nonab fun N normal sup => ?_
  exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_left fun e =>
    proper (by simpa [e] using sup)

end CatLib.GroupTheoreticalCategory
