/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:02:01 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.UnitaryExistence
public import CatLib.FusionCategory.ModularExtension.Minimal.HilbertLift
import CatLib.FusionCategory.ModularExtension.MinimalClasses.Existence
public import CatLib.FusionCategory.Unitarity.Embedding

/-! # Unitarizability and minimal extensions

The chosen marking of the symmetric center transports to a Hilbert model.
It follows that every minimal extension is unitarizable exactly when its
base is unitarizable. This also determines which Witt classes occur over
a fixed unitarizable base.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

namespace TensorCategory

/-- A minimal extension of a slightly degenerate fusion category admits a
Hilbert model precisely when its base does. Object and morphism universes
can be chosen independently on the two sides. -/
theorem IsMinimalExtension.unitaryModel_iff
    {B M : Type*} [Category* B] [Category* M] [Preadditive B] [Preadditive M]
    [Linear ℂ B] [Linear ℂ M] [MonoidalCategory B] [MonoidalCategory M]
    [BraidedCategory B] [BraidedCategory M] [AdmitsFusion ℂ B]
    {i : B ⥤ M} [i.Braided] (h : IsMinimalExtension i) (s : IsSlightlyDegenerate ℂ B) :
    Nonempty (UnitaryModel M) ↔ Nonempty (UnitaryModel B) := by
  let := h.isFusion
  let := (AdmitsMultitensor.hasDuals (k := ℂ) (C := M)).some
  let := AdmitsFusion.withDuals ℂ M
  let := (AdmitsMultitensor.hasDuals (k := ℂ) (C := B)).some
  let := AdmitsFusion.withDuals ℂ B
  constructor
  · let := h.full
    let := h.faithful
    let := h.linear
    let := h.additive
    exact UnitaryModel.of_embedding i (Functor.FullyFaithful.ofFullyFaithful i)
  · rintro ⟨V⟩
    let := V.braidedFusion
    obtain ⟨Z⟩ := s
    let D : SuperWitt.Model ℂ :=
      { C := V.Category, base := Z.postcomposeEquivalence V.braidedComparison.symm }
    let : CStarCategory D.C := inferInstanceAs (CStarCategory V.Category)
    let : UnitaryMonoidalCategory D.C := inferInstanceAs (UnitaryMonoidalCategory V.Category)
    obtain ⟨E,e⟩ := (h.precomp_equivalence V.braidedComparison.equiv.functor)
      |>.exists_minimalExtension_isEquivalentExtension
    exact e.unitaryModel_iff.mp (Fermionic.Extension.extendsBase (B := D) E).unitaryModel

variable {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [AdmitsFusion ℂ B]

/-- Over a slightly degenerate fusion category every marked class has
the same unitarizability obstruction, determined by its base. -/
theorem MinimalMext.isUnitarizable_iff (s : IsSlightlyDegenerate ℂ B) (x : MinimalMext B) :
    x.IsUnitarizable ↔ Nonempty (UnitaryModel B) := by
  induction x using Quotient.ind with
  | _ E => exact E.isMinimalExtension.unitaryModel_iff s

theorem _root_.CatLib.IsSlightlyDegenerate.nonempty_minimalMext (s : IsSlightlyDegenerate ℂ B) :
    Nonempty (MinimalMext B) := by
  let := (AdmitsMultitensor.hasDuals (k := ℂ) (C := B)).some
  obtain ⟨M,_,_,_,_,_,_,_,i,b,_,_,_,h,_⟩ := s.exists_minimal_extension
  exact ⟨(MinimalExtension.ofFunctor i h).cls⟩

namespace Mext

/-- Every algebraic class admits a unique unitary lift over a unitarizable
slightly degenerate base. -/
theorem forget_surjective (s : IsSlightlyDegenerate ℂ B) (u : Nonempty (UnitaryModel B)) :
    Function.Surjective (forget (B := B)) :=
  fun x => ((existsUnique_iff x).mpr ((x.isUnitarizable_iff s).mpr u)).exists

/-- A single unitary extension exists precisely when the base admits
a Hilbert model. -/
theorem nonempty_iff (s : IsSlightlyDegenerate ℂ B) :
    Nonempty (Mext B) ↔ Nonempty (UnitaryModel B) := by
  constructor
  · rintro ⟨x⟩
    exact ((forget x).isUnitarizable_iff s).mp ((unitarizableEquiv B x).property)
  · intro u
    obtain ⟨x,_⟩ := forget_surjective s u s.nonempty_minimalMext.some
    exact ⟨x⟩

theorem forget_bijective_iff (s : IsSlightlyDegenerate ℂ B) :
    Function.Bijective (forget (B := B)) ↔ Nonempty (UnitaryModel B) := by
  refine ⟨fun h => (nonempty_iff s).mp ?_,fun u => ⟨forget_injective,forget_surjective s u⟩⟩
  obtain ⟨x,_⟩ := h.surjective s.nonempty_minimalMext.some
  exact ⟨x⟩

/-- The canonical bijection for a Hilbert presentation of the base. -/
def forgetEquivOfModel (s : IsSlightlyDegenerate ℂ B) (u : Nonempty (UnitaryModel B)) :
    Mext B ≃ MinimalMext B :=
  Equiv.ofBijective forget ((forget_bijective_iff s).mpr u)

end Mext

end TensorCategory

namespace Fermionic
variable {B : SuperWitt.Model ℂ} {X : Witt.Model ℂ}

/-- The same criterion in the standard universes of the Witt group. -/
theorem Extends.unitaryModel_iff (h : Extends B X) :
    Nonempty (UnitaryModel X.C) ↔ Nonempty (UnitaryModel B.C) := by
  obtain ⟨i,m⟩ := h
  let E : Extension B := ⟨X,i,m⟩
  let := AdmitsFusion.ofExisting ℂ B.C
  exact E.isMinimalExtension.unitaryModel_iff ⟨B.base⟩

end Fermionic

namespace SuperWitt

/-- A unitarizable slightly degenerate category has exactly the usual
algebraic minimal-extension spectrum when one requires Hilbert presentations
of the total categories. -/
theorem baseChange_eq_classOf_iff_unitarizable (B : Model ℂ)
    (h : Nonempty (UnitaryModel B.C)) (x : WittGroup ℂ) :
    baseChange ℂ x = classOf B ↔
      ∃ X, Fermionic.Extends B X ∧ Nonempty (UnitaryModel X.C) ∧ Witt.classOf X = x := by
  rw [baseChange_eq_classOf_iff]
  constructor
  · rintro ⟨X,e,t⟩
    exact ⟨X,e,e.unitaryModel_iff.mpr h,t⟩
  · rintro ⟨X,e,_,t⟩
    exact ⟨X,e,t⟩

end SuperWitt
end CatLib
