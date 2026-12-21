/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:00:12 +08:00
-/
module

public import CatLib.FusionCategory.BraidedSubcategoryAction
public import CatLib.FusionCategory.Center.RepresentationPresentation
public import CatLib.FusionCategory.Witt.PointedCenter
public import CatLib.Models.GradedVec.Twist.Solvable

/-! # The orbit of Rep(G) in the center of Vec_G -/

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

/-- A fusion subcategory presented by a fully faithful braided embedding of Rep(G).
Its dimension and symmetry automatically make it Lagrangian. -/
def RepCopy (S : ClosedSimpleClasses 𝕜 (Center (Untwisted 𝕜 G))) : Prop :=
  ∃ (F : FDRep 𝕜 G ⥤ Z) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear 𝕜)
    (_ : F.Full) (_ : F.Faithful), ∀ X, S.property X ↔ F.essImage X

variable {S T : ClosedSimpleClasses 𝕜 (Center (Untwisted 𝕜 G))}

theorem RepCopy.smul (s : RepCopy S) (a : A) : RepCopy (a • S) := by
  obtain ⟨F,br,add,lin,full,faith,t⟩ := s
  refine Quotient.inductionOn a fun E => ?_
  refine ⟨F ⋙ E.equiv.functor,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,fun X => ?_⟩
  have m := (smul_eq_iff E S (of E • S)).mp rfl
  let Y := E.equiv.inverse.obj X
  let i : E.equiv.functor.obj Y ≅ X := E.equiv.counitIso.app X
  constructor
  · intro w
    obtain ⟨U,⟨e⟩⟩ := (t Y).mp ((m Y).mpr ((of E • S).property.prop_of_iso i.symm w))
    exact ⟨U,⟨E.equiv.functor.mapIso e ≪≫ i⟩⟩
  · rintro ⟨U,⟨e⟩⟩
    exact (of E • S).property.prop_of_iso e ((m (F.obj U)).mp
      ((t _).mpr ⟨U,⟨Iso.refl _⟩⟩))

theorem RepCopy.presentation (s : RepCopy S) :
    ∃ (F : FDRep 𝕜 G ⥤ Z) (_ : F.Braided) (_ : F.Additive)
      (_ : IsTensorFunctor 𝕜 F) (_ : F.Full),
      IsLagrangianEmbedding 𝕜 (Z) F ∧ ∀ X, S.property X ↔ F.essImage X := by
  obtain ⟨F,br,add,lin,full,faith,t⟩ := s
  let := symmetricFusionStructure 𝕜 G
  let (X : FDRep 𝕜 G) : Projective X :=
    projective_of_semisimple (IsMultifusionCategory.semisimple (k := 𝕜)) X
  obtain ⟨left,right⟩ := exact_of_all_projective F
  let : IsTensorFunctor 𝕜 F := {exactSeq := fun _ e => e.map_of_exact _}
  let := SimpleClass.fintype 𝕜 (Z)
  let := SimpleClass.fintype 𝕜 (FDRep 𝕜 G)
  have lag : IsLagrangianEmbedding 𝕜 (Z) F := by
    apply FusionImage.isLagrangianEmbedding_of_dim_sq 𝕜 F (Functor.FullyFaithful.ofFullyFaithful F)
      _ (isMugerNondegenerate_center 𝕜)
    · rw [globalFPDim_center,TwistedGradedVec.globalFPDim,
        FiniteGroupRepresentations.globalFPDim,Nat.card_eq_fintype_card]
    · exact (isTannakian_iff_exists_fdRep 𝕜 _).mpr
        ⟨G,inferInstance,inferInstance,⟨LinearBraidedEquivalence.refl⟩⟩
  exact ⟨F,br,add,inferInstance,full,lag,t⟩

theorem RepCopy.marked (s : RepCopy S) :
    ∃ E : LinearBraidedEquivalence 𝕜 Z Z, ∀ (X : Z) [Simple X],
      S.property X ↔ 0 < Module.finrank 𝕜 ((E.equiv.functor.obj X).1 ⟶ 𝟙_ V) := by
  obtain ⟨F,br,add,tens,full,lag,t⟩ := s.presentation
  obtain ⟨E,m⟩ := marked_untwisted_center F lag
  exact ⟨E,fun X _ => (t X).trans (m X)⟩

/-- Nikshych–Riepel, Proposition 7.6. Both equivalences detect the image
by the same multiplicity condition, so their composite carries S to T. -/
theorem RepCopy.transitive (s : RepCopy S) (t : RepCopy T) : ∃ a : A, a • S = T := by
  obtain ⟨E,p⟩ := s.marked
  obtain ⟨F,q⟩ := t.marked
  let H := E.trans F.symm
  refine ⟨of H,(smul_eq_iff_simple H S T).mpr (fun X _ => ?_)⟩
  let := simple_obj H.equiv.functor X
  rw [p X,q (H.equiv.functor.obj X)]
  let i : F.equiv.functor.obj (H.equiv.functor.obj X) ≅ E.equiv.functor.obj X :=
    F.equiv.counitIso.app _
  exact iff_of_eq (congrArg (fun n : ℕ => 0 < n)
    (Linear.homCongr 𝕜 ((Center.forget V).mapIso i) (Iso.refl (𝟙_ V))).finrank_eq.symm)

theorem RepCopy.orbit (s : RepCopy S) :
    MulAction.orbit (A) S = {T | RepCopy T} := by
  ext T
  exact ⟨fun ⟨a,e⟩ => e ▸ s.smul a,fun t => s.transitive t⟩

/-- The representation functor of the tautological G-grading gives
the distinguished point of the orbit. -/
def canonicalCopy (G : Type) [Group G] [Fintype G] :
    {S : ClosedSimpleClasses 𝕜 (Center (Untwisted 𝕜 G)) // RepCopy S} := by
  let := symmetricFusionStructure 𝕜 G
  let := SimpleClass.fintype 𝕜 (Untwisted 𝕜 G)
  let γ := lineGrading (trivialTwist 𝕜 G)
  have sur : γ.IsFaithful := (degreeClasses (trivialTwist 𝕜 G)).symm.surjective
  let F := γ.representationFunctor
  let ff := γ.representationFullyFaithful sur
  exact ⟨FusionImage.classes 𝕜 F ff,F,inferInstance,inferInstance,inferInstance,
    ff.full,ff.faithful,FusionImage.property 𝕜 F ff⟩

theorem RepCopy.stabilizer_index (s : RepCopy S) :
    (MulAction.stabilizer (A) S).index = Nat.card {T : Sub // RepCopy T} := by
  rw [Subgroup.index_eq_card,← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (A) S),
    s.orbit]
  rfl

theorem RepCopy.order (s : RepCopy S) :
    Nat.card (A) = Nat.card {T : Sub // RepCopy T} * Nat.card (MulAction.stabilizer (A) S) := by
  rw [← s.stabilizer_index,Subgroup.index_mul_card]

end TwistedGradedVec
end CatLib
