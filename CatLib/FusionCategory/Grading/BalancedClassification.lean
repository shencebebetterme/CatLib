/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:17:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentReconstruction

/-!
# Detecting equivalences on the balanced multiplication systems

Given two faithful gradings, extract their bimodule products and balanced
reassociations. They are graded tensor equivalent precisely when there is
a degree-preserving linear tensor equivalence between the resulting systems
of homogeneous objects. For two constructions over a fixed `B`, the same
test keeps track of the marked neutral functors.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§§6 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C D E J : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} E] [Category.{u} J]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E] [FusionCategory k J]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [Fintype (SimpleClass E)]
    [Fintype (SimpleClass J)] {γ : FusionGrading k C G} {δ : FusionGrading k D G}
    {ν : FusionGrading k E G} {ρ : FusionGrading k J G}

namespace FusionGrading.GradedEquivalence

/-- The identity equivalence preserves every homogeneous component. -/
def refl (γ : FusionGrading k C G) : γ.GradedEquivalence γ where
  equiv := CategoryTheory.Equivalence.refl
  additive := inferInstanceAs (𝟭 C).Additive
  linear := inferInstanceAs ((𝟭 C).Linear k)
  monoidal := inferInstanceAs (𝟭 C).Monoidal
  preserves _ _ := id

/-- The inverse is again graded since a graded equivalence reflects support. -/
def symm (e : γ.GradedEquivalence δ) : δ.GradedEquivalence γ where
  equiv := e.equiv.symm
  additive := by
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts e.equiv.inverse
    exact e.equiv.inverse.additive_of_preservesBinaryBiproducts
  linear := inferInstanceAs (e.equiv.inverse.Linear k)
  monoidal := e.equiv.inverseMonoidal
  preserves g Y h := (e.component_iff g _).mp
    ((δ.component k D g).prop_of_iso (e.equiv.counitIso.app Y).symm h)

/-- Compose the underlying linear monoidal equivalences in order. -/
def trans (e : γ.GradedEquivalence δ) (f : δ.GradedEquivalence ν) : γ.GradedEquivalence ν where
  equiv := e.equiv.trans f.equiv
  additive := inferInstanceAs (e.equiv.functor ⋙ f.equiv.functor).Additive
  linear := inferInstanceAs ((e.equiv.functor ⋙ f.equiv.functor).Linear k)
  monoidal := inferInstanceAs (e.equiv.functor ⋙ f.equiv.functor).Monoidal
  preserves g X h := f.preserves g _ (e.preserves g X h)

/-- Transport existence of graded equivalences along equivalences at both ends. -/
theorem congr (e : γ.GradedEquivalence δ) (f : ν.GradedEquivalence ρ) :
    Nonempty (δ.GradedEquivalence ρ) ↔ Nonempty (γ.GradedEquivalence ν) :=
  ⟨fun ⟨i⟩ => ⟨(e.trans i).trans f.symm⟩, fun ⟨i⟩ => ⟨(e.symm.trans i).trans f⟩⟩

end FusionGrading.GradedEquivalence

variable [Finite G]

namespace FusionGrading
attribute [local instance] neutralFusionCategory
variable (γ δ) (hf : γ.IsFaithful) (hd : δ.IsFaithful)

/-- The homogeneous system obtained using only the extracted bimodule
multiplications and their associativity maps. -/
abbrev balancedSystem := (γ.picardReassociation_compatible hf).system (γ.componentCorrection hf)

/-- The classification test on the extracted systems needs no functor on
mixed direct sums and allows different neutral categories. -/
theorem balancedClassification :
    Nonempty (γ.GradedEquivalence δ) ↔
      Nonempty ((γ.balancedSystem hf).Comparison (δ.balancedSystem hd)) :=
  ((γ.balancedReconstruction hf).congr (δ.balancedReconstruction hd)).trans
    ((γ.balancedSystem hf).gradedEquivalence_iff (δ.balancedSystem hd))

end FusionGrading

namespace PicardMultiplication.CompatibleReassociation
variable {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P Q : PicardMultiplication k G B} {a : P.Reassociation} {b : Q.Reassociation}
    (h : P.CompatibleReassociation a) (j : (P.homogeneousGrading a).Correction)
    (r : Q.CompatibleReassociation b) (l : (Q.homogeneousGrading b).Correction)

/-- The base inclusion before adjoining mixed direct sums. -/
abbrev neutralFunctor := (((P.presentation a).rescale j.val).extensionData
  (h.neutralTensor j)).neutralFunctor j.afterRescale

/-- Classification over the prescribed base. An equivalence of extensions
must intertwine the two embeddings of `B` by a monoidal isomorphism. -/
theorem classification_over :
    (∃ e : (h.system j).grading.GradedEquivalence (r.system l).grading,
      ∃ i : h.neutralFunctor j ⋙ (h.system j).inclusion ⋙ e.equiv.functor ≅
        r.neutralFunctor l ⋙ (r.system l).inclusion, i.hom.IsMonoidal) ↔
    (∃ p : (h.system j).Comparison (r.system l),
      ∃ i : h.neutralFunctor j ⋙ p.equiv.functor ≅ r.neutralFunctor l, i.hom.IsMonoidal) :=
  (h.system j).gradedEquivalence_over_iff (r.system l) (h.neutralFunctor j) (r.neutralFunctor l)

end PicardMultiplication.CompatibleReassociation
end CatLib
