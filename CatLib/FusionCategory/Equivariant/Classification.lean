/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:38:14 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.Recovery

/-! # Classification of fusion subcategories of an equivariantization

Galindo–Jones, Theorem 4.8 and Corollary 4.9(2).
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
local notation "D" => EquivariantObject G C
local notation "cc" => conjugateCarrier
open Functor.OplaxMonoidal
variable {P : ObjectProperty (EquivariantObject G C)}
variable (k : Type*) [Field k] [FusionCategory k C] [TensorGroupAction k G C]
namespace Triple
variable (T : Triple G C)
variable (S : Triple G C) [Fintype G]

/-- Inclusion reverses the subgroup and restricts the trivialization. -/
theorem objects_le_iff :
    T.objects ≤ S.objects ↔ T.E ≤ S.E ∧ S.H ≤ T.H ∧
      ∀ (g : G) (h : g ∈ T.H) (j : g ∈ S.H) (A : C) (a : T.E A) (b : S.E A),
        T.app h a = S.app j b := by
  constructor
  · intro le
    refine ⟨?_,?_,?_⟩
    · rw [← T.carrierImage_objects k, ← S.carrierImage_objects k]
      exact carrierImage_mono le
    · rw [← T.carrierKernel_objects k, ← S.carrierKernel_objects k]
      exact carrierKernel_antitone le
    intro g h j A a b
    have present : carrierImage T.objects A := by rw [T.carrierImage_objects k]; exact a
    obtain ⟨X,x,⟨r⟩⟩ := present
    obtain ⟨v,hv⟩ := le X x
    obtain ⟨u,hu⟩ := x
    apply (cancel_mono r.i).mp
    rw [T.natural h a u,S.natural j b v,← hu g h,← hv g j]
  · rintro ⟨incl,sub,eq⟩ X ⟨x,hx⟩
    exact ⟨incl _ x,fun g j => (hx g (sub j)).trans (eq g (sub j) j _ x (incl _ x))⟩

/-- The compatible objects uniquely determine all three parameters. -/
theorem objects_injective : Function.Injective (Triple.objects (G := G) (C := C)) := by
  intro A B e
  obtain ⟨le,sub,app⟩ := (A.objects_le_iff k B).mp e.le
  obtain ⟨ge,sup,_⟩ := (B.objects_le_iff k A).mp e.ge
  have im := le_antisymm le ge
  have ker := le_antisymm sub sup
  clear le ge sub sup e
  cases A with
  | mk E _ _ H _ a =>
    cases B with
    | mk F _ _ K _ b =>
      dsimp only at im ker app
      subst F K
      have p : @a = @b := by
        funext g h X x
        exact app g h h X x x
      subst b
      rfl

end Triple

variable [Fintype G] [CharZero k] [IsAlgClosed k]

/-- Galindo–Jones, Theorem 4.8. No quotient action or choice of coset
representatives is needed to recover the parameters. -/
def fusionSubcategoryEquiv :
    {P : ObjectProperty D // IsTensorSubcategory P} ≃ Triple G C where
  toFun P := recover k P.property
  invFun T := ⟨T.objects,T.objects_tensorSubcategory k⟩
  left_inv P := Subtype.ext (objects_recover k P.property)
  right_inv T := Triple.objects_injective k (objects_recover k (T.objects_tensorSubcategory k))

end CatLib.EquivariantObject
