/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:06:49 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Extension
public import CatLib.FusionCategory.Grading.TaggedGenerators

/-! # Realizations of homogeneous multiplication systems

The additive completion of a homogeneous system has the specified pieces,
the tensorators inherited from the singleton inclusion, and invertible
components over its neutral category. A realization in any graded category
is equivalent to a graded tensor equivalence out of this completion.
A chosen identification over a base category can be retained.

See ENO, *Fusion categories and homotopy theory*, §§6 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u vT uT
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {H C : Type (u+1)} [Category.{u} H] [Category.{u} C] [Preadditive H] [Linear k H]
  [MonoidalCategory H] [MonoidalPreadditive H] [MonoidalLinear k H]
  [FusionCategory k C] [Fintype (SimpleClass C)]

namespace HomogeneousSystem
variable (S : HomogeneousSystem k G H) (γ : FusionGrading k C G)

/-- The singleton objects generate the total category by finite sums. -/
def singletons : TensorGenerators k H S.Total where
  functor := S.inclusion
  ff := Functor.FullyFaithful.ofFullyFaithful _
  generate X := by
    obtain ⟨n,V,⟨e⟩⟩ := exists_rep_decomposition k X
    exact ⟨n,S.lift ∘ V,⟨biproduct.mapIso (fun t => (S.liftIso (V t)).symm) ≪≫ e.symm⟩⟩

/-- A homogeneous object of the completion is isomorphic to a singleton
of the specified degree. This includes the zero object in every fiber. -/
theorem exists_singleton (g : G) {X : S.Total} (h : S.grading.component k S.Total g X) :
    ∃ Y, S.degree Y = g ∧ Nonempty (S.inclusion.obj Y ≅ X) := by
  let e := S.fiberEquivalence g
  let m : S.grading.Component g := ⟨X,h⟩
  exact ⟨(e.inverse.obj m).obj,(e.inverse.obj m).property,
    ⟨(S.grading.component k S.Total g).ι.mapIso (e.counitIso.app m)⟩⟩

/-- Multiplication on the reconstructed pieces gives bimodule products
`Total_g ⊠_(Total₁) Total_h ≃ Total_(g*h)` with coherent comparisons. -/
def factorSystem : S.grading.ComponentFactorSystem.{vT,uT} :=
  S.grading.componentFactorSystem S.faithful

/-- A realization of the multiplication on `H` in a graded fusion category `C`.
The functor is fully faithful on the pieces and its image generates by sums. -/
structure Realization extends TensorGenerators k H C where
  preserves (X : H) : γ.component k C (S.degree X) (functor.obj X)

variable {S γ}

/-- A comparison on homogeneous pieces extends to arbitrary mixed sums. -/
def Realization.extend (r : S.Realization γ) : S.grading.GradedEquivalence γ := by
  let t := S.singletons.compare r.toTensorGenerators
  refine { equiv := t.equiv, preserves := ?_ }
  intro g X h
  obtain ⟨Y,rfl,⟨e⟩⟩ := S.exists_singleton g h
  exact (γ.component k C _).prop_of_iso ((t.iso.app Y).symm ≪≫ t.equiv.functor.mapIso e)
    (r.preserves Y)

/-- On the original pieces the extension realizes precisely the given
functor, including both its unit and tensor comparison maps. -/
def Realization.restriction (r : S.Realization γ) :
    S.inclusion ⋙ r.extend.equiv.functor ≅ r.functor :=
  (S.singletons.compare r.toTensorGenerators).iso

instance (r : S.Realization γ) : r.restriction.hom.IsMonoidal :=
  (S.singletons.compare r.toTensorGenerators).compatible

variable (S γ)

/-- Restriction to singleton matrices recovers a realization. -/
def restrict (e : S.grading.GradedEquivalence γ) : S.Realization γ where
  functor := S.inclusion ⋙ e.equiv.functor
  ff := S.singletons.ff.comp e.equiv.fullyFaithfulFunctor
  generate X := by
    obtain ⟨n,V,⟨a⟩⟩ := S.singletons.generate (e.equiv.inverse.obj X)
    exact ⟨n,V,⟨(e.equiv.functor.mapBiproduct (S.inclusion.obj ∘ V)).symm ≪≫
      e.equiv.functor.mapIso a ≪≫ e.equiv.counitIso.app X⟩⟩
  preserves X := e.preserves _ _ (S.component X)

/-- A graded category is equivalent to the extension constructed from `H`
exactly when it realizes its homogeneous multiplication. -/
theorem classification : Nonempty (S.grading.GradedEquivalence γ) ↔ Nonempty (S.Realization γ) :=
  ⟨Nonempty.map (S.restrict γ),Nonempty.map Realization.extend⟩

/-- The equivalence criterion with a marking `N : B ⥤ H`, for example an
identification of the prescribed neutral category `B` with the degree-one fiber. -/
theorem classification_over {B : Type*} [Category* B] [MonoidalCategory B]
    (N : B ⥤ H) [N.Monoidal] (J : B ⥤ C) [J.Monoidal] :
    (∃ e : S.grading.GradedEquivalence γ, ∃ i : N ⋙ S.inclusion ⋙ e.equiv.functor ≅ J,
      i.hom.IsMonoidal) ↔
    (∃ r : S.Realization γ, ∃ i : N ⋙ r.functor ≅ J, i.hom.IsMonoidal) := by
  constructor
  · rintro ⟨e,i,hi⟩
    exact ⟨S.restrict γ e,i,hi⟩
  · rintro ⟨r,i,hi⟩
    exact ⟨r.extend,Functor.isoWhiskerLeft N r.restriction ≪≫ i,
      (inferInstance : (Functor.whiskerLeft N r.restriction.hom ≫ i.hom).IsMonoidal)⟩

end HomogeneousSystem

namespace FusionGrading
variable (γ : FusionGrading k C G) (hf : γ.IsFaithful)

/-- Extract the homogeneous system of any faithful fusion grading. -/
def system : HomogeneousSystem k G γ.Homogeneous where
  degree X := X.degree
  mul _ _ := rfl
  orthogonal := γ.tagged_orthogonal
  models := γ.taggedModel
  unit := γ.taggedUnitScalars
  right _ _ := inferInstance
  left _ _ := inferInstance
  cover := γ.taggedCover hf

/-- The original tensor functor is a realization of the extracted system. -/
def realization : (γ.system hf).Realization γ where
  toTensorGenerators := γ.homogeneousGenerators
  preserves X := X.member

/-- Extracting the components and multiplying them back reconstructs the
original category by a linear, degree-preserving strong monoidal equivalence. -/
def reconstruct : (γ.system hf).grading.GradedEquivalence γ :=
  (γ.realization hf).extend

/-- Reconstruction preserves the given inclusion of the neutral category. -/
def reconstructNeutral :
    γ.neutralTags ⋙ (γ.system hf).inclusion ⋙ (γ.reconstruct hf).equiv.functor ≅
    γ.neutralTags ⋙ γ.homogeneousInclusion :=
  Functor.isoWhiskerLeft γ.neutralTags (γ.realization hf).restriction

instance : (γ.reconstructNeutral hf).hom.IsMonoidal :=
  inferInstanceAs (Functor.whiskerLeft γ.neutralTags (γ.realization hf).restriction.hom).IsMonoidal

end FusionGrading
end CatLib
