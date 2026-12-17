/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:37:38 +08:00
-/
module

public import CatLib.Models.GradedHilbert.Modular
public import CatLib.Models.GradedHilbert.Recoupling
public import CatLib.Models.GradedHilbert.StandardLines
public import CatLib.TensorCategory.Unitary.Modular

/-! # Unitary modular categories from real recoupling and unitary exchanges -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionChannels
namespace CatLib.GradedHilbert.Recoupled
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I] {N : FusionChannels I} (A : N.Recoupling ℂ)
    [BraidedCategory A.Space] [RigidCategory A.Space]

/-- A positive ribbon dimension on each graded line gives positivity on every simple. -/
theorem positive_trace_of_lines (r : RibbonStructure A.Space) (dim : I → ℂ)
    (positive : ∀ a, ∃ d : ℝ, 0 < d ∧ dim a = (d : ℂ))
    (traceLine : ∀ a, (r.trace (𝟙 (show A.Space from GradedVec.line ℂ a))).asHom =
      dim a • 𝟙 (𝟙_ A.Space)) (X : A.Space) [Simple X] :
    ∃ d : ℝ, 0 < d ∧ (TensorCategory.unitEndEquiv (k := ℂ) (C := A.Space)).symm
      (r.trace (𝟙 X)) = (d : ℂ) := by
  obtain ⟨a, ⟨e⟩⟩ := GradedVec.line_iso_simple ℂ X
  obtain ⟨d, hd, ha⟩ := positive a
  refine ⟨d, hd, (TensorCategory.unitEndEquiv (k := ℂ) (C := A.Space)).symm_apply_eq.mpr ?_⟩
  let L : A.Space := GradedVec.line ℂ a
  have traceEq : r.trace (𝟙 X) = r.trace (𝟙 L) := by simpa using r.trace_conjugate (show L ≅ X from e) (𝟙 L)
  rw [traceEq]
  apply End.ext
  change (r.trace (𝟙 L)).asHom = (d : ℂ) • 𝟙 (𝟙_ A.Space)
  rw [← ha]
  exact traceLine a

/-- The vacuum-normalized solutions on the based lines supply a standard solution
for each simple isomorphism class of the Hilbert realization. -/
theorem standardSolutions_of_lines (r : RibbonStructure A.Space)
    (realF : ∀ a b c d e f, star (A.F a b c d e f) = A.F a b c d e f)
    (dim : I → ℂ) (positive : ∀ a, ∃ d : ℝ, 0 < d ∧ dim a = (d : ℂ))
    (selfDual : ∀ a, N.allows a a N.unit)
    (vacuum : ∀ a, dim a * A.F a a a a N.unit N.unit = 1)
    (traceLine : ∀ a, (r.trace (𝟙 (show A.Space from GradedVec.line ℂ a))).asHom =
      dim a • 𝟙 (𝟙_ A.Space)) :
    letI U : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
    letI : RigidCategory (Recoupled A) := U.rigid
    (ribbon A r).HasStandardSolutions := by
  let U : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
  let : RigidCategory (Recoupled A) := U.rigid
  intro i
  let _ := simple_obj (forget A) i.rep
  obtain ⟨a, ⟨e⟩⟩ := GradedVec.line_iso_simple ℂ ((forget A).obj i.rep)
  obtain ⟨d, hd, eq⟩ := positive a
  let L : Recoupled A := line a
  refine ⟨L, L, ⟨(forget A).preimageIso (show (forget A).obj L ≅ (forget A).obj i.rep from e)⟩, ?_⟩
  exact exists_standard_ribbon_line A realF r a (selfDual a) d hd (eq ▸ vacuum a) (eq ▸ traceLine a)

/-- Choose the intrinsic Hilbert dagger on the recoupling model. Modularity and
positivity are checked on the original graded spaces. The two phase conditions
control the adjoints of the crossing and twist on every Hilbert space. -/
@[instance_reducible] def unitaryModular (r : RibbonStructure A.Space) (hm : r.IsModular ℂ)
    (realF : ∀ a b c d e f, star (A.F a b c d e f) = A.F a b c d e f)
    (R : I → I → I → ℂ) (t : I → ℂˣ)
    (symm : ∀ a b c, N.allows a b c = N.allows b a c)
    (nonzero : ∀ a b c, N.allows a b c → R a b c ≠ 0)
    (crossing : ∀ X Y : A.Space, (β_ X Y).hom = N.crossingHom R X Y)
    (twistMap : ∀ X : A.Space, r.θ.hom.app X = scaleDegrees (fun a => (t a : ℂ)) X)
    (rphase : ∀ a b c, N.allows a b c → star (R a b c) = (R a b c)⁻¹)
    (tphase : ∀ a, star (t a : ℂ) = (t a : ℂ)⁻¹)
    (positive : ∀ (X : A.Space) [Simple X], ∃ d : ℝ, 0 < d ∧
      (TensorCategory.unitEndEquiv (k := ℂ) (C := A.Space)).symm (r.trace (𝟙 X)) = (d : ℂ))
    (standard : letI U : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
                letI : RigidCategory (Recoupled A) := U.rigid
                (ribbon A r).HasStandardSolutions) :
    UMTC (Recoupled A) := by
  letI U : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
  letI : FusionCategory ℂ (Recoupled A) := U.toFusionCategory
  letI : RigidCategory (Recoupled A) := U.rigid
  letI : Abelian (Recoupled A) := U.abelian
  letI : Linear ℂ (Recoupled A) := U.linear
  letI : MonoidalPreadditive (Recoupled A) := U.monoidalPreadditive
  letI : IsFusionCategory ℂ (Recoupled A) := U.toFusionCategory.toIsFusionCategory
  letI : BraidedCategory (Recoupled A) := braided A
  letI : (forget A).Additive := { map_add := rfl }
  letI : (forget A).Linear ℂ := { map_smul := fun _ _ => rfl }
  letI : BraidedFusionCategory ℂ (Recoupled A) := .ofExisting ℂ _
  letI : PremodularCategory ℂ (Recoupled A) := .ofRibbon ℂ (ribbon A r)
  letI : ModularFusionCategory ℂ (Recoupled A) := .ofModular ℂ (isModular A r hm)
  apply UnitaryModularTensorCategory.ofExisting
  constructor
  · intro X Y
    let X' : A.Space := (forget A).obj X
    let Y' : A.Space := (forget A).obj Y
    have he : β_ X' Y' = N.crossing symm R nonzero X' Y' := Iso.ext (crossing X' Y')
    change GradedHilbert.dagger (InducedCategory.homMk (β_ X' Y').hom :
      tensor N X Y ⟶ tensor N Y X) = InducedCategory.homMk (β_ X' Y').inv
    rw [he]
    exact dagger_crossing N symm R rphase X Y
  · intro X
    let H : GradedHilbert I := X
    let X' : A.Space := H.obj
    have he : r.θ.app X' = (degreeTwist t).app X' := Iso.ext (twistMap X')
    change GradedHilbert.dagger (InducedCategory.homMk (r.θ.app X').hom : H ⟶ H) =
      (InducedCategory.homMk (r.θ.app X').inv : H ⟶ H)
    rw [he]
    change GradedHilbert.dagger (InducedCategory.homMk (scaleDegrees (fun a => (t a : ℂ)) H.obj) : H ⟶ H) =
      InducedCategory.homMk (scaleDegrees (fun a => (t a : ℂ)⁻¹) H.obj)
    simpa only [tphase] using dagger_scaleDegrees (fun a => (t a : ℂ)) H
  · intro X hX
    let _ := simple_obj (forget A) X
    obtain ⟨d, hd, eq⟩ := positive ((forget A).obj X)
    refine ⟨d, hd, (scalar_trace A r (𝟙 X)).trans ?_⟩
    simpa only [CategoryTheory.Functor.map_id] using eq
  · exact standard

end CatLib.GradedHilbert.Recoupled
