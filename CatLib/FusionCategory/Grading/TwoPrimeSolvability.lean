/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:16:49 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SolvableTower
public import CatLib.FusionCategory.Grading.PrimePowerSolvability
public import CatLib.FusionCategory.Center.EquivalentDimensions
public import CatLib.FusionCategory.Witt.PointedCenterCriterion
public import CatLib.Models.GradedVec.Twist.Solvable

/-! # Group-theoretical cases of the categorical Burnside theorem

The pointed Morita partner has the same global Frobenius–Perron dimension
and admits an actual tower of cyclic extensions. For Rep(G) the positive
embedding Rep(G) → Z(Rep(G)) is Lagrangian by the center dimension formula.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical

/-- EGNO 9.15.9 for any group-theoretical fusion category, over an
algebraically closed field of characteristic zero. -/
theorem IsGroupTheoreticalFusion.solvable_of_two_prime_dimension
    {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C] [FusionCategory k C]
    (h : IsGroupTheoreticalFusion k C) {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (dim : fusionGlobalFPDim (C := C) k = ((p ^ a * q ^ b : ℕ) : ℝ)) :
    IsSolvableFusion k C := by
  obtain ⟨P, pointed, centers⟩ := h
  obtain ⟨E⟩ := centers.nonempty_linearBraidedEquivalence
  exact ⟨P, cyclicallyNilpotent_of_pointed_two_prime_dimension k pointed hp hq
    ((globalFPDim_of_center_equivalence k E.equiv).symm.trans dim), centers⟩

universe u
variable (k G : Type u) [Field k] [IsAlgClosed k] [Group G] [Finite G]

/-- The cyclic tower for Vec_G^ω allows any associator cocycle and works
in arbitrary characteristic, including when the characteristic divides |G|. -/
theorem TwistedGradedVec.cyclicallyNilpotent_of_two_prime_order {ω : G → G → G → kˣ}
    (h : IsAssociatorCocycle ω) {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (order : Nat.card G = p ^ a * q ^ b) :
    CyclicallyNilpotentSubcategory (⊤ : ObjectProperty (TwistedGradedVec ω h)) := by
  let := FiniteGroupCharacter.solvable_of_card_dvd_two_prime_powers hp hq G (dvd_of_eq order)
  exact TwistedGradedVec.cyclicallyNilpotent_of_solvable h

/-- The forward implication of EGNO 9.8.5(ii) for the twisted pointed model. -/
theorem TwistedGradedVec.solvable_of_solvable [Group.IsSolvable G] {ω : G → G → G → kˣ}
    (h : IsAssociatorCocycle ω) : IsSolvableFusion k (TwistedGradedVec ω h) :=
  solvable_of_cyclicallyNilpotent (TwistedGradedVec.cyclicallyNilpotent_of_solvable h)

namespace FiniteGroupRepresentations
variable [CharZero k]
local instance : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false

/-- Every finite group representation category is group-theoretical. Its copy
in the Drinfeld center is Lagrangian because the center has square dimension. -/
theorem groupTheoretical : IsGroupTheoreticalFusion k (FDRep k G) := by
  let := Fintype.ofFinite G
  let A := FDRep k G
  let : BraidedFusionCategory k (Center A) := BraidedFusionCategory.ofExisting k _
  let F := Center.ofBraided A
  let ff : F.FullyFaithful := centerOfBraidedFullyFaithful
  let : F.Full := ff.full
  let : F.Faithful := ff.faithful
  let : F.Additive := { map_add := by intros; apply Center.ext; rfl }
  let : F.Linear k := { map_smul := by intros; apply Center.ext; rfl }
  let : IsTensorFunctor k F := by
    let (X : A) : Projective X := FusionCategory.projective k X
    obtain ⟨left, right⟩ := exact_of_all_projective F
    exact { exactSeq := fun _ h => h.map_of_exact _ }
  let := SimpleClass.fintype k A
  let := SimpleClass.fintype k (Center A)
  apply (groupTheoretical_iff_lagrangianRepresentation k).mpr
  refine ⟨G, inferInstance, inferInstance, F, inferInstance, inferInstance, inferInstance,
    inferInstance, FusionImage.isLagrangianEmbedding_of_dim_sq k F ff ?_
      (isMugerNondegenerate_center k) (globalFPDim_center k)⟩
  exact (isTannakian_iff_exists_fdRep k A).mpr
    ⟨G, inferInstance, inferInstance, ⟨LinearBraidedEquivalence.refl⟩⟩

/-- EGNO 9.15.9 for Rep(G), over every algebraically closed field of
characteristic zero, with the usual representation category. -/
theorem solvable_of_two_prime_order {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (order : Nat.card G = p ^ a * q ^ b) : IsSolvableFusion k (FDRep k G) :=
  (groupTheoretical k G).solvable_of_two_prime_dimension hp hq
    ((globalFPDim k G).trans (by exact_mod_cast order))

end FiniteGroupRepresentations
end CatLib
