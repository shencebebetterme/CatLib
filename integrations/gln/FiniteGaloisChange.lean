/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:29:30 +08:00
-/
import integrations.gln.FrobeniusOnLines
import AnabelianGeometry.Foundations.FieldTheory.GaloisTheory.OpenSubgroupFixedFields
import AnabelianGeometry.Foundations.FieldTheory.KummerTower.GaloisCorrespondence

/-! # Finite quotients after extending the base field inside a closure -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open HE IntermediateField
variable {F L : Type} [Field F] [Field L] [Algebra F L]
    [Algebra L (Cl F)] [IsScalarTower F L (Cl F)]

def arith (N : OpenNormalSubgroup (GK F)) : IntermediateField F (Cl F) :=
  fixedField N.toSubgroup ⊓ separableClosure F (Cl F)

theorem arith_properties (N : OpenNormalSubgroup (GK F)) :
    FiniteDimensional F (arith N) ∧ IsGalois F (arith N) ∧
      (arith N).fixingSubgroup = N.toSubgroup := by
  obtain ⟨fd,gal,le⟩ := OpenNormalFixedField.fixSep N.toSubgroup N.isOpen inferInstance
  refine ⟨fd,gal,le_antisymm le fun g m => (mem_fixingSubgroup_iff _ _).mpr ?_⟩
  exact fun z hz => (mem_fixedField_iff _ _).mp hz.1 _ m

variable (L) in
def geometricField (N : OpenNormalSubgroup (GK F)) : IntermediateField L (Cl F) :=
  adjoin L (arith N : Set (Cl F))

theorem simple (M : IntermediateField F (Cl F)) [FiniteDimensional F M] [Algebra.IsSeparable F M] :
    ∃ x : Cl F, adjoin F {x} = M := by
  obtain ⟨x,e⟩ := Field.exists_primitive_element F M
  have h := congrArg (fun D : IntermediateField F M => D.map M.val) e
  rw [adjoin_map,Set.image_singleton] at h
  refine ⟨_,h.trans ?_⟩
  ext z
  exact ⟨fun ⟨x,_,e⟩ => e ▸ x.property,fun m => ⟨⟨z,m⟩,mem_top,rfl⟩⟩

theorem enlarge_simple (x : Cl F) : adjoin L (adjoin F {x} : Set (Cl F)) = adjoin L {x} := by
  refine le_antisymm (adjoin_le_iff.mpr ?_)
    (adjoin_simple_le_iff.mpr (subset_adjoin _ _ (mem_adjoin_simple_self _ _)))
  exact show adjoin F {x} ≤ (adjoin L {x}).restrictScalars F from
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self L x)

variable (L) in
theorem field_properties (N : OpenNormalSubgroup (GK F)) :
    FiniteDimensional L (geometricField L N) ∧ Algebra.IsSeparable L (geometricField L N) ∧
      Module.finrank L (geometricField L N) ≤ Nat.card (GK F ⧸ N.toSubgroup) := by
  obtain ⟨fd,gal,eq⟩ := arith_properties N
  have dim : Module.finrank F (arith N) = Nat.card (GK F ⧸ N.toSubgroup) := by
    rw [← index_fixingSubgroup_eq_finrank,eq,Subgroup.index_eq_card]
  unfold geometricField
  obtain ⟨x,e⟩ := simple (arith N)
  have sep : IsSeparable F x := (show x ∈ arith N by rw [← e]; exact mem_adjoin_simple_self _ _).2
  have alg : IsIntegral F x := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x)
  have algL : IsIntegral L x := alg.tower_top
  rw [← dim,← e,enlarge_simple]
  refine ⟨adjoin.finiteDimensional algL,
    (isSeparable_adjoin_simple_iff_isSeparable L _).mpr (sep.tower_top L),?_⟩
  rw [adjoin.finrank algL,adjoin.finrank alg]
  have d := minpoly.dvd_map_of_isScalarTower F L x
  exact (Polynomial.natDegree_le_of_dvd d
    ((minpoly.monic alg).map (algebraMap F L)).ne_zero).trans Polynomial.natDegree_map_le

variable (N : OpenNormalSubgroup (GK F))

abbrev quotient := QuotientGroup.mk' N.toSubgroup

theorem agrees (g h : GK F) :
    quotient N g = quotient N h ↔ ∀ z ∈ arith N, g z = h z := by
  rw [quotient,QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq,
    ← (arith_properties N).2.2,IntermediateField.mem_fixingSubgroup_iff]
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  change g.symm (h z) = z ↔ _
  rw [AlgEquiv.symm_apply_eq,eq_comm]

omit [Algebra F L] [IsScalarTower F L (Cl F)] in
theorem agrees_field {g h : GK F}
    (onbase : ∀ x : L, g (algebraMap L _ x) = h (algebraMap L _ x)) :
    quotient N g = quotient N h ↔ ∀ z ∈ geometricField L N, g z = h z := by
  rw [agrees]
  refine ⟨fun m z hz => ?_,fun m z hz => m z (subset_adjoin _ _ hz)⟩
  induction hz using adjoin_induction with
  | mem x hx => exact m x hx
  | algebraMap x => exact onbase x
  | add _ _ _ _ ih ik => rw [map_add,map_add,ih,ik]
  | inv _ _ ih => rw [map_inv₀,map_inv₀,ih]
  | mul _ _ _ _ ih ik => rw [map_mul,map_mul,ih,ik]

theorem fixes_field (g : Cl F ≃ₐ[L] Cl F) (h : g.restrictScalars F ∈ N) :
    ∀ z ∈ geometricField L N, g z = z := by
  have base (x : L) : g.restrictScalars F (algebraMap L _ x) = (1 : GK F) (algebraMap L _ x) :=
    g.commutes _
  apply (agrees_field N base).mp
  rw [map_one]
  exact (QuotientGroup.eq_one_iff _).mpr h

omit [Algebra F L] [IsScalarTower F L (Cl F)] in
theorem stable_field (g : GK F) (mapL : ∀ x : L, ∃ y : L, g (algebraMap L _ x) = algebraMap L _ y)
    (z : Cl F) (hz : z ∈ geometricField L N) : g z ∈ geometricField L N := by
  obtain ⟨fd,gal,_⟩ := arith_properties N
  induction hz using adjoin_induction with
  | mem x hx =>
    have h := (normal_iff_forall_map_le' (K := arith N)).mp inferInstance g
    exact subset_adjoin _ _ (h ⟨x,hx,rfl⟩)
  | algebraMap x =>
    obtain ⟨y,h⟩ := mapL x
    rw [h]
    exact (geometricField L N).algebraMap_mem _
  | add _ _ _ _ ih ik => rw [map_add]; exact add_mem ih ik
  | inv _ _ ih => rw [map_inv₀]; exact inv_mem ih
  | mul _ _ _ _ ih ik => rw [map_mul]; exact mul_mem ih ik

end CatLib.Frobenius.Gln.TameLine
