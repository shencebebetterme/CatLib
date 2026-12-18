/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:19:04 +08:00
-/
module

public import CatLib.FusionCategory.Braid.CrossedCenter
public import CatLib.FusionCategory.Braid.LabelProjectors

/-! # The action on the group of neutral simples -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {γ : FusionGrading k C G}

    [CategoricalGroupAction G C] [TensorGroupAction k G C] (B : CrossedBraiding γ)
open CategoricalGroupAction EquivariantObject
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable {A : Type u} [CommGroup A] [Finite A]
    (e : A ≃ SimpleClass (γ.Component 1))
local notation "D" => γ.Component 1
set_option quotPrecheck false
local notation "U" => (γ.component k C 1).ι
local notation "S" => γ.neutralClasses

omit [CategoricalGroupAction G C] [TensorGroupAction k G C] [CommGroup A] [Finite A] in
theorem eq_of_iso {i j : A} (f : (e i).rep.obj ≅ (e j).rep.obj) : i = j := by
  apply e.injective
  let a : (e i).rep ≅ (e j).rep := (γ.component k C 1).isoMk f
  simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨a⟩

include B in
theorem permutation (g : G)
    (mul : ∀ i j, Nonempty ((e i).rep ⊗ (e j).rep ≅ (e (i*j)).rep)) :
    ∃ t : A ≃* A, ∀ i, Nonempty ((act C g).obj (e i).rep.obj ≅ (e (t i)).rep.obj) := by
  have ex (i : A) : ∃ j, Nonempty ((act C g).obj (e i).rep.obj ≅ (e j).rep.obj) := by
    let X : γ.Component 1 := ⟨_,B.translate_neutral g (e i).rep.property⟩
    have : Simple X.obj := (simple_obj_iff (act C g) _).mpr
      ((S).simple_underlying (e i).rep)
    let : (U).PreservesMonomorphisms := (γ.component k C 1).preservesMonomorphisms_ι_of_isNormalEpiCategory
    let : Simple ((U).obj X) := inferInstanceAs (Simple X.obj)
    have : Simple X := (U).simple_of_simple_obj X
    obtain ⟨j,hj⟩ := e.surjective (SimpleClass.of X)
    refine ⟨j,?_⟩
    rw [hj]
    exact ⟨(U).mapIso (SimpleClass.repOfIso X).symm⟩
  choose t ht using ex
  let a (i : A) := (ht i).some
  have inj : Function.Injective t := by
    intro i j h
    apply eq_of_iso e
    apply (act C g).preimageIso
    exact a i ≪≫ eqToIso (by rw [h]) ≪≫ (a j).symm
  refine ⟨{ Equiv.ofBijective t ⟨inj,Finite.surjective_of_injective inj⟩ with map_mul' := ?_ },ht⟩
  intro i j
  change t (i*j) = t i * t j
  apply eq_of_iso e
  exact (a (i*j)).symm ≪≫ (act C g).mapIso ((U).mapIso (mul i j).some.symm) ≪≫
    (Functor.Monoidal.μIso (act C g) _ _).symm ≪≫ (a i ⊗ᵢ a j) ≪≫
    (U).mapIso (mul (t i) (t j)).some

end CatLib.CrossedBraiding
