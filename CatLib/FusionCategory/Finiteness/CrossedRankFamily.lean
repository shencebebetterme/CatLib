/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:46:24 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.FusionCategory.Finiteness.CrossedRank
public import CatLib.TensorCategory.Crossed.Reindex
public import Mathlib.Algebra.Group.Shrink

/-! # Rank finiteness for crossed braidings on unbundled categories

The gauging correspondence uses an object universe containing the morphism
universe. Gauging and recovering once gives an equivalent presentation in
that universe, even when the original category has large morphism types.
The resulting equivalence between two members of a family is on the input
categories themselves. We first reindex the group by an isomorphic copy
in the universe of the ground field. Both the grading and equivariance
of the resulting equivalence are then recovered over the original group.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace CrossedEquivalence
open MonoidalCategory CategoricalGroupAction Functor.LaxMonoidal Functor.OplaxMonoidal
attribute [local instance] CrossedEquivalence.monoidal
variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {γ : FusionGrading k C G} {τ : FusionGrading k D G}
    {B : CrossedBraiding γ} {A : CrossedBraiding τ} (e : CrossedEquivalence B A)

local notation "F" => e.equiv.toFunctor
local notation "η" => lineatorIso F

/-- The action comparison in the direction `F(T_g X) ⟶ T'_g(F X)`
is the inverse lineator. It respects the multiplication isomorphisms. -/
theorem inverse_lineator_mul (g h : G) (X : C) :
    (η g).inv.app ((act C h).obj X) ≫ (act D g).map ((η h).inv.app X) ≫
        (mulIso D g h).hom.app ((F).obj X) =
      (F).map ((mulIso C g h).hom.app X) ≫ (η (g*h)).inv.app X := by
  have l :
      (act D g).map ((η h).hom.app X) ≫ (η g).hom.app ((act C h).obj X) ≫
          (F).map ((mulIso C g h).hom.app X) =
        (mulIso D g h).hom.app ((F).obj X) ≫ (η (g*h)).hom.app X :=
    EquivariantObject.lineator_mul e.equiv.toModuleFunctor g h X
  rw [← cancel_mono ((η (g*h)).hom.app X)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [← l, ← Category.assoc ((act D g).map _), ← Functor.map_comp,
    Iso.inv_hom_id_app, (act D g).map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
  exact (Category.comp_id _).symm

/-- The crossing identity with inverse tensorators and inverse lineator. -/
theorem cross_oplax {X : C} {g : G} (hx : γ.component k C g X) (Y : C) :
    (F).map (B.cross hx Y).hom ≫ δ (F) ((act C g).obj Y) X ≫
        (η g).inv.app Y ▷ (F).obj X =
      δ (F) X Y ≫ (A.cross (e.component hx) ((F).obj Y)).hom := by
  rw [← cancel_epi (μ (F) X Y), ← Category.assoc, e.cross]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_app, id_whiskerRight]
  exact Category.comp_id _

end CrossedEquivalence

universe v w u
section Model
open MonoidalCategory CategoricalGroupAction EquivariantObject
open Deequivariantization FiniteGroupRepresentations RightModules GaloisAlgebra BraidedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    {C : Type w} [Category.{v} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] {γ : FusionGrading k C G}
    (B : CrossedBraiding γ)

local notation "F" => gaugedRep k G C
local notation "A" => algebra F
local notation "D" => Deequivariantization.Modules F
local notation "σ" => mapAction F (functionAlgebra k G) (rightTranslation k G)

/-- Recovery along the canonical marking gives a model in the universe of
the gauging correspondence. No inequality between the input universes is needed. -/
theorem exists_gauging_model [NeZero (Fintype.card G : k)] :
    ∃ Y : Gauging.Crossed.{v,w} k G, Nonempty (CrossedEquivalence B Y.crossing) := by
  let := B.gauging
  let := B.gaugedRepBraided
  let : (F).Full := (gaugedRepFullyFaithful (k:=k) (G:=G) (C:=C)).full
  let : (F).Faithful := (gaugedRepFullyFaithful (k:=k) (G:=G) (C:=C)).faithful
  let et := functionAlgebra_connectedEtale F
  let := et.1.1
  let := RightModules.fusion k (A).X et
  let := SimpleClass.fintype k D
  let : CentralMonObj (A).X := braidedCentralMonObj A
  let : IsCentralAction A σ := ⟨fun g X => braiding_naturality_left (actHom A σ g) X⟩
  let := Deequivariantization.action F
  let : RigidCategory D := (RightModules.fusion k (A).X et).rigid
  let : MonoidalPreadditive D := (RightModules.fusion k (A).X et).monoidalPreadditive
  let : TensorGroupAction k G D := GaloisAlgebra.tensorAction k A σ
  obtain ⟨τ, b, _, _, e⟩ := B.exists_crossed_equivalence
  exact ⟨{ carrier := D, grading := τ, crossing := b }, e⟩

end Model

open CategoricalGroupAction
universe t

/-- Jones–Morrison–Nikshych–Rowell, Corollary 4.7 (quantum-topology R227).
The base field, group, objects and morphisms may all have different universes.
No faithfulness of the grading is required. -/
theorem exists_bound (k : Type u) (G : Type t) [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Finite G] (r : ℕ) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type w) [∀ i, Category.{v} (C i)]
      [∀ i, FusionCategory k (C i)] [∀ i, Fintype (SimpleClass (C i))]
      [∀ i, CategoricalGroupAction G (C i)] [∀ i, TensorGroupAction k G (C i)]
      (γ : ∀ i, FusionGrading k (C i) G) (B : ∀ i, CrossedBraiding (γ i)),
      (∀ i, Nat.card (SimpleClass (C i)) ≤ r) →
        ∃ i j, i ≠ j ∧ Nonempty (CrossedEquivalence (B i) (B j)) := by
  let e : Shrink.{u} G ≃* G := Shrink.mulEquiv
  let : Finite (Shrink.{u} G) := Finite.of_equiv G e.symm.toEquiv
  let := Fintype.ofFinite (Shrink.{u} G)
  obtain ⟨N,hN⟩ := Gauging.Crossed.exists_bound.{v,w} k (Shrink.{u} G) r
  refine ⟨N, ?_⟩
  intro C _ _ _ _ _ γ B rank
  let : ∀ i, CategoricalGroupAction (Shrink.{u} G) (C i) :=
    fun i => restrict e.toMonoidHom (C i)
  let : ∀ i, TensorGroupAction k (Shrink.{u} G) (C i) :=
    fun i => restrictTensor e.toMonoidHom (C i) k
  choose X a using fun i => ((B i).reindex e).exists_gauging_model
  have hX (i) : Nat.card (SimpleClass (X i).carrier) ≤ r := by
    rw [← Nat.card_congr (SimpleClass.equivOfEquivalence (a i).some.equiv.toFunctor.asEquivalence)]
    exact rank i
  obtain ⟨i,j,ne,⟨f⟩⟩ := hN X hX
  exact ⟨i,j,ne,(nonempty_crossedEquivalence_reindex_iff e).mp
    ⟨((a i).some.trans f).trans (a j).some.symm⟩⟩

end CatLib.CrossedBraiding
