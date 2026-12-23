/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:52:05 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalGenerator
public import CatLib.TensorCategory.Module.SimpleTransport
public import CatLib.TensorCategory.Module.SimpleAlgebraExact

/-! # Induction of exact module categories along a tensor inclusion

Choose the sum of representatives of all simple objects as a generator.
The corresponding algebra has semisimple regular right module. Tensor
inclusions preserve this property, which suffices for the stable radical
criterion even if the original module category is decomposable.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped CategoryTheory.Obj MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts
universe v
variable (k : Type*) [Field k] {C : Type*} [Category.{v} C] [FiniteTensorCategory k C]
    {M : Type*} [Category.{v} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

open ModuleInternalHom in
/-- Every exact action admits an algebra model with semisimple regular module. -/
theorem exists_semisimple_regular (ex : IsExactModuleAction C M) :
    ∃ R : Mon C, IsFiniteSemisimple (regular R.X) ∧
      Nonempty (ModuleEquivalence C M (RightModules R.X)) := by
  let := FiniteAbelianCategory.finite_simples (C := M) k
  let := Fintype.ofFinite (SimpleClass M)
  let e := Fintype.equivFin (SimpleClass M)
  let V := fun j => (e.symm j).rep
  let m := ⨁ V
  choose H rep using fun n : M => exists_rep (C := C) k m n
  let t := fun n => (rep n).some
  have gen : ∀ j : SimpleClass M, ∃ X : C, IsSubquotientOf j.rep (X ⊙ₗ m) := by
    intro j
    obtain ⟨i,rfl⟩ := e.symm.surjective j
    exact ⟨𝟙_ C, m, (λₗ[C] m).inv, biproduct.π V i, inferInstance, inferInstance⟩
  let D := reconstructionOfSimpleFactors k t ex gen
  let G := D.toFunctor
  let : G.IsEquivalence := D.isEquivalence
  let : G.Additive := rightExactFunctor_le_additiveFunctor _ _ G (inferInstanceAs (PreservesFiniteColimits G))
  let r : G.obj m ≅ regular (endAlgebra (t m)).X := comparisonGeneratorIso t
  refine ⟨endAlgebra (t m), ⟨_,G.obj ∘ V,?_,⟨r.symm ≪≫ G.mapBiproduct V⟩⟩,⟨D⟩⟩
  intro i
  exact simple_obj G (V i)

variable [IsAlgClosed k]
/-- Semisimplicity at the regular module suffices for exactness. -/
theorem exact_of_semisimple_regular (A : C) [MonObj A] (ss : IsFiniteSemisimple (regular A)) :
    IsExactModuleAction C (RightModules A) := by
  have := finiteAbelian_of_preservesFiniteColimits k A
  apply exact_of_stable_radical_zero k (rightModuleMonad A).forget (fun _ _ => Iso.refl _)
  intro T Q proj f hf
  let p : Q.A ⊙ₗ regular A ⟶ Q := actionMap Q
  have : Epi p := by
    have : IsSplitEpi Q.a := IsSplitEpi.mk' ⟨_, Q.unit⟩
    exact @Monad.algebra_epi_of_epi _ _ (rightModuleMonad A) _ _ p (inferInstanceAs (Epi Q.a))
  let j := Projective.factorThru (𝟙 Q) p
  have : IsSplitMono j := IsSplitMono.mk' ⟨p, Projective.factorThru_comp ..⟩
  apply hf.zero_of_mono_translate Q.A j
  intro Y g hg
  obtain ⟨_,V,s,⟨e⟩⟩ := ss
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro i
  apply (cancel_epi (λₗ[C] Y).hom).mp
  have h := hg (𝟙_ C) (V i) ((λₗ[C] _).hom ≫ e.hom ≫ biproduct.π V i)
  simpa only [unit_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc, zero_comp, comp_zero]
    using h

variable {B : Type*} [Category* B] [FiniteTensorCategory k B]
    (F : C ⥤ B) [F.Monoidal] [F.Additive] [IsTensorFunctor k F] [F.Full]

include k in
theorem semisimple_map_regular (A : C) [MonObj A] (ss : IsFiniteSemisimple (regular A)) :
    IsFiniteSemisimple (regular (F.obj A)) := by
  let G := mapAlgebra F A
  let : G.Additive := ⟨fun {_ _ f g} => Monad.Algebra.Hom.ext (F.map_add (f := f.f) (g := g.f))⟩
  obtain ⟨_,V,s,⟨e⟩⟩ := ss
  exact ⟨_,G.obj ∘ V,fun i => simple_mapAlgebra k F A (V i),
    ⟨G.mapIso e ≪≫ G.mapBiproduct V⟩⟩

end CatLib.RightModules
