/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:41:58 +08:00
-/
module

public import CatLib.FusionCategory.Witt.LagrangianEmbedding
public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.FusionCategory.Grading.RepresentationCentralizer
public import CatLib.FusionCategory.Center.LagrangianTransport
public import CatLib.FusionCategory.Pointed.GradedPresentation
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import CatLib.Models.FiniteGroupRepresentations.Dimension
public import CatLib.TensorCategory.Tannaka.Reconstruction

/-! # A Lagrangian copy of Rep(G) in a pointed center

For a pointed category P the classes of invertible objects grade P, one
simple per degree. Representations of that group embed into Z(P) as
central objects with carrier a sum of units (EGNO 9.13.5).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
universe u v
variable (k : Type u) [Field k] [IsAlgClosed k] {P : Type v} [Category.{u} P]
  [PointedFusionCategory k P]

/-- The group of invertible classes gives a faithful grading. It can be
chosen in the universe of the ground field, even for a large category. -/
theorem PointedFusionCategory.exists_bijective_grading [Fintype (SimpleClass P)] :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (γ : FusionGrading k P G),
      Function.Bijective γ.degree := by
  let : Simple (𝟙_ P) := FusionCategory.simpleUnit k
  let pt := (inferInstance : PointedTensorCategory k P).pointed
  let s := simpleClassEquivTensorUnits pt
  let : Finite (Skeleton P)ˣ := Finite.of_equiv _ s
  let G := Shrink.{u} (Skeleton P)ˣ
  let e : G ≃* (Skeleton P)ˣ := { (equivShrink _).symm with map_mul' := equivShrink_symm_mul }
  let := Fintype.ofEquiv (SimpleClass P) (s.trans e.symm.toEquiv)
  let d : FusionGrading k P G := {
    degree := s.trans e.symm.toEquiv
    mul_degree := fun i j t nz => by
      obtain ⟨f, hf⟩ := (fusion_coeff_ne_zero_iff k i j t).mp nz
      let : Simple (i.rep ⊗ j.rep) := ((pt _ inferInstance).tensor (pt _ inferInstance)).simple
      let := isIso_of_hom_simple hf
      apply e.injective
      change e (e.symm (s t)) = e (e.symm (s i) * e.symm (s j))
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
      apply Units.ext
      change toSkeleton t.rep = toSkeleton i.rep * toSkeleton j.rep
      rw [← Skeleton.toSkeleton_tensorObj]
      exact toSkeleton_eq_toSkeleton_iff.mpr ⟨asIso f⟩ }
  exact ⟨G, inferInstance, inferInstance, d, (s.trans e.symm.toEquiv).bijective⟩

variable [CharZero k] {D : Type*} [Category* D] [BraidedFusionCategory k D]

/-- A Lagrangian Tannakian subcategory presented by a braided embedding of
finite group representations. The witnesses include exactness and fullness. -/
def HasLagrangianRepresentation (D : Type*) [Category* D] [BraidedFusionCategory k D] : Prop :=
  ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (F : FDRep k G ⥤ D)
    (_ : F.Braided) (_ : F.Additive) (_ : IsTensorFunctor k F) (_ : F.Full),
    IsLagrangianEmbedding k D F

omit [IsAlgClosed k] [CharZero k] in
private theorem tensorFunctorOfEmbedding {A : Type*} [Category* A] [FusionCategory k A]
    (F : A ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Faithful] : IsTensorFunctor k F := by
  let (X : A) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  obtain ⟨left, right⟩ := exact_of_all_projective F
  exact { exactSeq := fun _ h => h.map_of_exact _ }

/-- An abstract Lagrangian Tannakian subcategory can be presented by
representations of a finite group, without changing its essential image. -/
theorem IsLagrangianEmbedding.hasLagrangianRepresentation {A : Type*} [Category* A]
    [FusionCategory k A] [SymmetricCategory A] (F : A ⥤ D) [F.Braided] [F.Additive]
    [IsTensorFunctor k F] [F.Full] (lag : IsLagrangianEmbedding k D F) :
    HasLagrangianRepresentation k D := by
  obtain ⟨G, group, finite, ⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k A).mp lag.1
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := FiniteGroupRepresentations.symmetricFusionStructure k G
  let : RigidCategory (FDRep k G) := FiniteGroupRepresentations.rigid k G
  let T := E.symm.equiv.functor ⋙ F
  let : IsTensorFunctor k T := tensorFunctorOfEmbedding k T
  refine ⟨G, group, inferInstance, T, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact (isTannakian_iff_exists_fdRep k (FDRep k G)).mpr ⟨G, group, finite, ⟨LinearBraidedEquivalence.refl⟩⟩
  · simpa only [T, Functor.essImage_comp_of_essSurj] using lag.2

/-- The pointed-center-to-Lagrangian direction of EGNO 9.13.5. The witness
is the central representation embedding transported along the given equivalence. -/
theorem PointedFusionCategory.hasLagrangianRepresentation_of_center
    (E : LinearBraidedEquivalence k (Center P) D) (nd : IsMugerNondegenerate D) :
    HasLagrangianRepresentation k D := by
  let := FiniteAbelianCategory.finite_simples (C := P) (k := k)
  let := Fintype.ofFinite (SimpleClass P)
  obtain ⟨G, grp, ft, γ, bij⟩ := exists_bijective_grading (P := P) k
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := FiniteGroupRepresentations.symmetricFusionStructure k G
  let F := γ.representationFunctor ⋙ E.equiv.functor
  let ff := (γ.representationFullyFaithful bij.surjective).comp E.equiv.fullyFaithfulFunctor
  let : F.Full := ff.full
  let : F.Faithful := ff.faithful
  let : IsTensorFunctor k F := tensorFunctorOfEmbedding k F
  let := FiniteAbelianCategory.finite_simples (C := D) (k := k)
  let := Fintype.ofFinite (SimpleClass D)
  let := FiniteAbelianCategory.finite_simples (C := FDRep k G) (k := k)
  let := Fintype.ofFinite (SimpleClass (FDRep k G))
  refine ⟨G, grp, ft, F, inferInstance, inferInstance, inferInstance, inferInstance,
    FusionImage.isLagrangianEmbedding_of_dim_sq k F ff ?_ nd ?_⟩
  · exact (isTannakian_iff_exists_fdRep k _).mpr
      ⟨G, grp, inferInstance, ⟨LinearBraidedEquivalence.refl⟩⟩
  · rw [← fusionGlobalFPDim_equivalence k E.equiv, FusionCenter.globalFPDim_center k,
      FiniteGroupRepresentations.globalFPDim k G, Nat.card_eq_fintype_card,
      (pointed_iff_globalFPDim_eq_rank k).mp (inferInstance : PointedTensorCategory k P).pointed,
      Fintype.card_congr (Equiv.ofBijective _ bij)]

section GroupTheoretical
variable {C : Type v} [Category.{u} C] [FusionCategory k C]
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

/-- A group-theoretical fusion category has a Lagrangian copy of Rep(G) in its center. -/
theorem IsGroupTheoreticalFusion.hasLagrangianRepresentation (h : IsGroupTheoreticalFusion k C) :
    HasLagrangianRepresentation k (Center C) := by
  obtain ⟨P, pt, centers⟩ := h
  let := PointedFusionCategory.ofExisting k P.carrier pt
  obtain ⟨E⟩ := centers.nonempty_linearBraidedEquivalence
  exact PointedFusionCategory.hasLagrangianRepresentation_of_center k E.symm (isMugerNondegenerate_center k)

end GroupTheoretical
end CatLib
