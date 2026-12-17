/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:08:33 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Restriction
public import CatLib.FusionCategory.Grading.FusionQuotients
public import CatLib.FusionCategory.Grading.SolvableInvertible
public import CatLib.FusionCategory.Grading.SolvableProducts
public import CatLib.FusionCategory.Grading.TwoPrimeSolvability
public import CatLib.FusionCategory.Grading.RepresentationCentralizer

/-! # Solvability of Rep(G) and of twisted graded spaces

EGNO 9.8.5(ii). The grading of twisted graded spaces embeds Rep(G)
into the center. In the converse direction use restriction to the
commutator subgroup. It is proper by (iii), since a nontrivial
one-dimensional representation factors through the abelianization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical commutatorElement FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts FusionCenter.centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

universe u
variable (k G : Type u) [Field k] [Group G]

namespace FiniteGroupRepresentations

/-- A one-dimensional representation of a perfect group is trivial. -/
theorem line_of_perfect (perfect : commutator G = ⊤) (V : FDRep k G)
    (one : Module.finrank k V = 1) : Nonempty (V ≅ 𝟙_ (FDRep k G)) := by
  have commute (g h : G) : V.ρ g * V.ρ h = V.ρ h * V.ρ g := by
    obtain ⟨c,e,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one one (V.ρ g)
    rw [e]
    change (c • (1 : Module.End k V)) * V.ρ h = V.ρ h * (c • (1 : Module.End k V))
    simp
  have sub : commutator G ≤ V.ρ.ker := by
    apply Subgroup.commutator_le.mpr
    intro g _ h _
    change V.ρ ⁅g,h⁆ = 1
    rw [commutatorElement_def,map_mul,map_mul,map_mul,commute g h,mul_assoc (V.ρ h) (V.ρ g) (V.ρ g⁻¹),
      ← map_mul _ g, mul_inv_cancel,map_one,mul_one,← map_mul,mul_inv_cancel,map_one]
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one one
  refine ⟨Action.mkIso e.symm.toFGModuleCatIso ?_⟩
  intro g
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change e.symm (V.ρ g v) = e.symm v
  rw [show V.ρ g = 1 from sub (perfect.symm ▸ Subgroup.mem_top g)]
  rfl

variable [Finite G] [IsAlgClosed k] [CharZero k]
local instance {A : Type u} [Group A] [Finite A] : NeZero (Nat.card A : k) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

/-- Every subgroup inherits solvability of its representation category. -/
theorem solvable_subgroup (h : IsSolvableFusion k (FDRep k G)) (H : Subgroup G) :
    IsSolvableFusion k (FDRep k H) := by
  let := restrictMonoidal k H
  let := isTensorFunctor_of_fusion k (restrict k H)
  exact h.quotient (restrict k H) (restrict_dominant k H)

/-- Every nontrivial group with solvable representation category has
a proper commutator subgroup. -/
theorem commutator_lt_top [Nontrivial G] (h : IsSolvableFusion k (FDRep k G)) :
    commutator G < ⊤ := by
  have ne : fusionGlobalFPDim (C := FDRep k G) k ≠ 1 := by
    rw [globalFPDim]
    exact_mod_cast (Finite.one_lt_card (α := G)).ne'
  obtain ⟨V,inv,nt⟩ := h.exists_invertible ne
  obtain ⟨W,⟨e⟩,_⟩ := inv
  have eq := (fusionFPDim_iso k e).trans (fusionFPDim_unit k)
  rw [fusionFPDim_tensor,fusionFPDim_eq_finrank,fusionFPDim_eq_finrank] at eq
  have prod : Module.finrank k V * Module.finrank k W = 1 := by exact_mod_cast eq
  exact lt_top_iff_ne_top.mpr fun t => nt (line_of_perfect k G t V (Nat.eq_one_of_dvd_one ⟨_,prod.symm⟩))

/-- The converse for ordinary representation categories, by induction
on the group order. -/
theorem solvable_of_solvable_category (h : IsSolvableFusion k (FDRep k G)) :
    Group.IsSolvable G := by
  generalize hn : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    cases subsingleton_or_nontrivial G
    · infer_instance
    · have lt := Subgroup.card_lt_of_lt (commutator_lt_top k G h)
      rw [Subgroup.card_top,hn] at lt
      exact Group.isSolvable_commutator_iff.mp
        (ih _ lt (commutator G) (solvable_subgroup k G h _) rfl)

end FiniteGroupRepresentations

variable [Finite G] [IsAlgClosed k] [CharZero k]
local instance : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

/-- The faithful grading of Vec_G^ω embeds Rep(G) into its center. -/
theorem TwistedGradedVec.solvable_rep {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω)
    (s : IsSolvableFusion k (TwistedGradedVec ω h)) : IsSolvableFusion k (FDRep k G) := by
  let := Fintype.ofFinite G
  let := SimpleClass.fintype k (TwistedGradedVec ω h)
  let γ := lineGrading h
  have f : γ.IsFaithful := (degreeClasses h).symm.surjective
  let := (γ.representationFullyFaithful f).full
  exact s.center.of_full γ.representationFunctor

/-- EGNO 9.8.5(ii), including arbitrary associator twists. -/
theorem TwistedGradedVec.solvable_iff {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) :
    IsSolvableFusion k (TwistedGradedVec ω h) ↔ Group.IsSolvable G :=
  ⟨fun s => FiniteGroupRepresentations.solvable_of_solvable_category k G (solvable_rep k G h s),
    fun _ => solvable_of_solvable k G h⟩

/-- EGNO 9.8.5(ii), for ordinary representations of finite groups. -/
theorem FiniteGroupRepresentations.solvable_iff :
    IsSolvableFusion k (FDRep k G) ↔ Group.IsSolvable G := by
  refine ⟨solvable_of_solvable_category k G,fun _ => ?_⟩
  let h : IsAssociatorCocycle (fun _ _ _ : G => (1 : kˣ)) := by intro a b c d; simp
  exact TwistedGradedVec.solvable_rep k G h (TwistedGradedVec.solvable_of_solvable k G h)

end CatLib
