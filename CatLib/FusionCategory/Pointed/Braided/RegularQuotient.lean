/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:49:15 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Braided.PrimeReduction
import CatLib.FusionCategory.EssentialImage

/-! # Independence of the embedding used for a pointed quotient

When every noninvertible simple has dimension equal to the order of the
pointed part, a fusion subcategory of that order can contain no such
simple. This identifies the image of every fully faithful representation
functor of the prescribed order. A braided embedding gives a regular
function algebra whose actual module category is recognized by its form.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding.IsometricAction
open CategoryTheory MonoidalCategory AbelianThreeCocycle Finset
open Deequivariantization ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4000
set_option maxHeartbeats 1350000

universe v u
section Unique
variable {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)]
    (G : Type) [Group G] [Fintype G]
    (dims : ∀ i : SimpleClass C, ¬ IsTensorInvertible i.rep → fusionFPDim ℂ i.rep = Nat.card G)
    (prime : (Nat.card G).Prime) (mass : (invertibles ℂ C).fpDim = Nat.card G)
    (central : invertibles ℂ C ≤ centralizerClasses ℂ (⊤ : ObjectProperty C))

include dims prime mass

omit [Group G] [Fintype G] in
theorem unique_subcategory (S : ClosedSimpleClasses ℂ C) (d : S.fpDim = Nat.card G) :
    S = invertibles ℂ C := by
  have sub : S ≤ invertibles ℂ C := by
    intro i hi
    change IsTensorInvertible i.rep
    by_contra ni
    have b := single_le_sum (f := fun j : SimpleClass C => fusionFPDim ℂ j.rep ^ 2)
      (fun _ _ => sq_nonneg _) (show i ∈ univ.filter S.mem from mem_filter.mpr ⟨mem_univ i,hi⟩)
    rw [← fpDim_eq_sum,d,dims i ni] at b
    have pos : 1 < (Nat.card G : ℝ) := by exact_mod_cast prime.one_lt
    nlinarith
  exact sub.eq_or_lt.resolve_right fun lt => (strictMono_fpDim lt).ne (d.trans mass.symm)

section Embedding
variable (F : FDRep ℂ G ⥤ C) [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful] [F.Monoidal]

theorem embedding_image : F.essImage = pointedSubcategory := by
  let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := SimpleClass.fintype ℂ (FDRep ℂ G)
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  have d : (FusionImage.classes ℂ F ff).fpDim = Nat.card G := by
    rw [FusionImage.fpDim,FiniteGroupRepresentations.globalFPDim]
  rw [← invertibles_property ℂ C,← unique_subcategory G dims prime mass _ d]
  exact funext fun X => propext (FusionImage.property ℂ F ff X).symm

include central in
theorem embedding_central : ∀ V X, Centralizes X (F.obj V) := by
  intro V X
  have mem := F.obj_mem_essImage V
  rw [embedding_image G dims prime mass F,← invertibles_property ℂ C] at mem
  have t := (property_le_iff ..).mpr central (F.obj V) mem
  rw [centralizerClasses_property] at t
  exact (t X trivial).symm

end Embedding
end Unique

variable {G H : Type} [Group G] [Fintype G] [CommGroup H] [Fintype H]
    {T : Type*} {c : T → cocycles H ℂˣ} (K : ∀ t, IsometricAction G (c t))
    {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The category of modules over the image of the regular algebra recovers
the pointed model even if the embedding was chosen independently. -/
theorem regular_quotient
    (dims : ∀ i : SimpleClass C, ¬ IsTensorInvertible i.rep → fusionFPDim ℂ i.rep = Nat.card G)
    (prime : (Nat.card G).Prime) (mass : (invertibles ℂ C).fpDim = Nat.card G)
    (central : invertibles ℂ C ≤ centralizerClasses ℂ (⊤ : ObjectProperty C))
    (total : fusionGlobalFPDim (C := C) ℂ / Nat.card G = Nat.card H)
    (pt : ∀ {D : Type (max u v)} [Category.{v} D] [BraidedFusionCategory ℂ D]
      (J : C ⥤ D) [J.Braided] [J.Additive], IsDominant J →
      fusionGlobalFPDim (C := D) ℂ = Nat.card H → IsPointedTensorCategory (C := D))
    (marks : MarksFreeActions.{max u v} K)
    (F : FDRep ℂ G ⥤ C) [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful] [F.Braided] :
    letI := braidedFusion F (embedding_central G dims prime mass central F)
    ∃ t, Nonempty (LinearBraidedEquivalence ℂ (Modules F) (RibbonModel (c t))) ∧
      Nonempty (LinearBraidedEquivalence ℂ C (K t).Model) := by
  let z := embedding_central G dims prime mass central F
  let := braidedFusion F z
  let J := (rightModuleMonad (algebra F).X).free
  let : J.Braided := quotientBraided F z
  have ker (i : SimpleClass C) (hi : IsTensorInvertible i.rep) :
      IsSumOfTensorUnits (J.obj i.rep) := by
    have mem : F.essImage i.rep := by
      rw [embedding_image G dims prime mass F,← invertibles_property ℂ C,simple_rep]
      exact hi
    obtain ⟨V,⟨a⟩⟩ := mem
    exact (free_isSumOfTensorUnits F V).iso (J.mapIso a)
  have d := (dim_modules F z).trans total
  exact quotient_model K dims (dominant_free F) (recovered F z) ker d
    (pt J (dominant_free F) d) marks

end CatLib.PointedBraiding.IsometricAction
