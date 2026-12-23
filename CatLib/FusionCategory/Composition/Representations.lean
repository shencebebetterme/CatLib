/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:24:55 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Refinement
public import CatLib.FusionCategory.Grading.TwoPrimeTannakian
public import CatLib.Models.GradedVec.Twist.Solvable

/-! # Composition factors of representation categories and their Morita partners -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center
  neutralCarriersFusion ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C D : Type (u+1)} [Category.{u} C] [FusionCategory k C]
  [Category.{u} D] [FusionCategory k D]
  {G : Type u} [Group G] [Fintype G]


variable {s t : List Factor.{u}}
open scoped FiniteGroupRepresentations
local instance {L : Type u} [Group L] [Finite L] : NeZero (Nat.card L : k) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

theorem GroupSeries.of_dimension (p : GroupSeries G s) [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) (hf : γ.IsFaithful)
    (h : fusionGlobalFPDim (C := C) k = Fintype.card G) : Composition k C s := by
  have dim : fusionGlobalFPDim (C := γ.Component 1) k = 1 := by
    rw [γ.globalFPDim_neutral_eq]
    apply mul_left_cancel₀ (show (Fintype.card G : ℝ) ≠ 0 by positivity)
    rw [← γ.faithful_iff_fpDim.mp hf,mul_one,h]
  have q : Composition k (γ.Component 1) [] := .vec (by rw [globalFPDim_center,dim,one_pow])
  simpa using p.refine γ hf q

theorem GroupSeries.twisted (p : GroupSeries G s) {ω : G → G → G → kˣ}
    (h : IsAssociatorCocycle ω) : Composition k (TwistedGradedVec ω h) s := by
  let := SimpleClass.fintype k (TwistedGradedVec ω h)
  exact p.of_dimension (TwistedGradedVec.lineGrading h)
    (TwistedGradedVec.degreeClasses h).symm.surjective (TwistedGradedVec.globalFPDim h)

theorem GroupSeries.groupTheoretical (p : GroupSeries G s) {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} (m : HaveEquivalentCenters k C (TwistedGradedVec ω h)) :
    Composition k C s := (p.twisted h).transfer m.symm

/-- A central copy of Rep(G) of full dimension suffices. -/
theorem GroupSeries.of_representation (p : GroupSeries G s)
    (F : FDRep k G ⥤ Center C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (dim : fusionGlobalFPDim (C := C) k = Nat.card G) : Composition k C s := by
  obtain ⟨M,Z,sums⟩ := exists_partner_trivializing_representation F
  let := SimpleClass.fintype k M.carrier
  obtain ⟨γ,hf⟩ := CentralFiber.exists_grading (F ⋙ Z.equiv.functor) sums
  have h := (globalFPDim_of_center_equivalence k Z.equiv).symm.trans dim
  rw [Nat.card_eq_fintype_card] at h
  exact (p.of_dimension γ hf h).transfer (HaveEquivalentCenters.ofLinear Z.symm)

variable (k) in
/-- Natale, Corollary 5.3. -/
theorem GroupSeries.rep (p : GroupSeries G s) : Composition k (FDRep k G) s := by
  let F := Center.ofBraided (FDRep k G)
  let ff : F.FullyFaithful := centerOfBraidedFullyFaithful
  let := ff.full
  let := ff.faithful
  let : F.Additive := { map_add := by intros; apply Center.ext; rfl }
  let : F.Linear k := { map_smul := by intros; apply Center.ext; rfl }
  exact p.of_representation F (FiniteGroupRepresentations.globalFPDim k G)

theorem GroupSeries.morita {L : Type u} [Group L] [Fintype L]
    (p : GroupSeries G s) (q : GroupSeries L t)
    (m : AreCategoricallyMoritaEquivalent.{u+1,u} k (FDRep k G) (FDRep k L)) :
    List.Perm s t ∧ s.length = t.length := by
  have e := (p.rep k).morita (q.rep k) m
  exact ⟨e,e.length_eq⟩

def groupFactors (G : Type u) [Group G] [Finite G] : Multiset Factor.{u} :=
  (group_series G).choose

variable (k) in
include k in
/-- Categorical Jordan–Hölder also proves independence of the group series. -/
theorem GroupSeries.factors_eq (p : GroupSeries G s) :
    groupFactors G = (s : Multiset Factor) :=
  Multiset.coe_eq_coe.mpr (((group_series G).choose_spec.rep k).unique (p.rep k))

theorem factors_rep (w : IsWeaklyGroupTheoreticalFusion k (FDRep k G)) :
    factors w = groupFactors G := ((group_series G).choose_spec.rep k).factors_eq w

theorem factors_groupTheoretical (w : IsWeaklyGroupTheoreticalFusion k C)
    {ω : G → G → G → kˣ} {h : IsAssociatorCocycle ω}
    (m : HaveEquivalentCenters k C (TwistedGradedVec ω h)) :
    factors w = groupFactors G := ((group_series G).choose_spec.groupTheoretical m).factors_eq w

theorem groupFactors_morita {L : Type u} [Group L] [Fintype L]
    (m : AreCategoricallyMoritaEquivalent.{u+1,u} k (FDRep k G) (FDRep k L)) :
    groupFactors G = groupFactors L :=
  Multiset.coe_eq_coe.mpr ((group_series G).choose_spec.morita
    (group_series L).choose_spec m).1

end CatLib.FusionSeries
