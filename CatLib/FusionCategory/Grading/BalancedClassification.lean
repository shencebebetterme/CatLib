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
