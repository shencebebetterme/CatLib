/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:06:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SchurTransport
public import CatLib.FusionCategory.Symmetric.FiniteSplitting
public import CatLib.TensorCategory.Growth

/-! # Detecting nonfaithfulness via permutation relations

A faithful symmetric tensor functor reflects permutation relations.
An object whose images can have arbitrarily many independent lines
therefore obstructs faithful functors into categories of subexponential
growth.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits AlternatingPower
set_option backward.isDefEq.respectTransparency false

namespace TensorPermutation
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] [Linear k C]
    [MonoidalCategory D] [SymmetricCategory D]

section
variable [Preadditive D] [Linear k D]

/-- Faithful additive symmetric tensor functors reflect relations. -/
theorem HasRelation.reflect (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
    {X : C} {n : ℕ} (h : HasRelation k (F.obj X) n) : HasRelation k X n := by
  obtain ⟨a,c,ha⟩ := h
  refine ⟨a,c,?_⟩
  apply (End.linearEquiv (R := k)).injective
  rw [map_zero]
  apply F.map_injective
  apply (cancel_epi (comparison F X n).hom).mp
  change _ ≫ F.map (action _ _ _ _).asHom = _
  rw [← functor_action F k, ha, End.zero_asHom, F.map_zero, zero_comp, comp_zero]

end

variable [CharZero k] [IsAlgClosed k] [Abelian D] [Linear k D] [LocallyFinite k D]

/-- A category with such an object cannot be embedded by a linear
symmetric tensor functor into a category of subexponential growth. -/
theorem not_faithful_of_no_relation {X : C} (h : ∀ n, ¬ HasRelation k X n)
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] (growth : HasSubexponentialGrowth D) :
    ¬ F.Faithful := by
  intro faithful
  obtain ⟨n,r⟩ := growth.exists_relation k (F.obj X)
  exact h n (r.reflect F)

end TensorPermutation

/-- The identity quasi-tensor functor gives the growth estimate. -/
theorem FiniteTensorCategory.growth (k : Type*) [Field k] [IsAlgClosed k]
    (D : Type*) [Category* D] [FiniteTensorCategory k D] : HasSubexponentialGrowth D := by
  let q : QuasiTensorStructure k (𝟭 D) :=
    { faithful := inferInstance
      linear := inferInstance
      exactSeq := fun _ h => h
      tensorIso := Iso.refl _
      unitIso := Iso.refl _ }
  exact q.subexponentialGrowth k

/-- Choose n of the m unit summands in a displayed summand. -/
def OrthogonalLines.ofUnitSummand {D : Type*} [Category* D] [MonoidalCategory D]
    [Preadditive D] [HasFiniteBiproducts D] {m n : ℕ} {Y : D} (e : Fin n ↪ Fin m)
    (i : (⨁ fun _ : Fin m => 𝟙_ D) ⟶ Y) (p : Y ⟶ (⨁ fun _ : Fin m => 𝟙_ D))
    (h : i ≫ p = 𝟙 _) : OrthogonalLines Y n where
  line _ := 𝟙_ D
  inverse _ := ⟨𝟙_ D, ⟨ρ_ _⟩⟩
  i j := biproduct.ι (fun _ : Fin m => 𝟙_ D) (e j) ≫ i
  p j := p ≫ biproduct.π (fun _ : Fin m => 𝟙_ D) (e j)
  retract j := by rw [Category.assoc, ← Category.assoc i, h, Category.id_comp, biproduct.ι_π_self]
  orth j l ne := by
    rw [Category.assoc, ← Category.assoc i, h, Category.id_comp, biproduct.ι_π_ne _ (e.injective.ne ne)]

/-- Transport a family of independent lines along an isomorphism. -/
def OrthogonalLines.ofIso {D : Type*} [Category* D] [MonoidalCategory D]
    [Preadditive D] {m : ℕ} {Y Z : D} (d : OrthogonalLines Y m)
    (i : Z ≅ Y) : OrthogonalLines Z m where
  line := d.line
  inverse := d.inverse
  i j := d.i j ≫ i.inv
  p j := i.hom ≫ d.p j
  retract j := by rw [Category.assoc, i.inv_hom_id_assoc, d.retract]
  orth j l ne := by rw [Category.assoc, i.inv_hom_id_assoc, d.orth j l ne]

end CatLib
