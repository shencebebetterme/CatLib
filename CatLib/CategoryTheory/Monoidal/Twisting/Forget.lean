/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:45:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Equivalence

/-! # The group of tensor autoequivalences and the forgetful homomorphism

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §3.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C} {B : TensorReassociation D} {P : TensorReassociation E}

/-- The group `Aut⊗(C)` of monoidal isomorphism classes of tensor autoequivalences. -/
def TensorAut (A : TensorReassociation C) := Quotient (Strong.setoid (A := A) (B := A))

namespace TensorAut

/-- Take the monoidal isomorphism class. -/
def of (f : Strong A A) : TensorAut A := Quotient.mk _ f

theorem of_eq (f g : Strong A A) : of f = of g ↔ f.Isomorphic g := Quotient.eq

instance : One (TensorAut A) := ⟨of (.refl A)⟩
instance : Mul (TensorAut A) :=
  ⟨Quotient.map₂ (fun f g => g.trans f) fun _ _ h _ _ k => Strong.Isomorphic.comp k h⟩
instance : Inv (TensorAut A) := ⟨fun a => of a.out.symm⟩

theorem of_mul (f g : Strong A A) : of f * of g = of (g.trans f) := rfl

instance : Group (TensorAut A) := Group.ofRightAxioms
  (by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun f g h => (of_eq _ _).mpr ⟨Iso.refl _, fun X Y => ?_⟩
    simp only [Strong.trans, Comparison.comp, CategoryTheory.Equivalence.trans_functor,
      CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
      Iso.refl_hom, NatTrans.id_app, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Functor.map_comp, assoc, A.map_id, comp_id, id_comp])
  (by
    intro a
    refine Quotient.inductionOn a fun f => (of_eq _ _).mpr ⟨Iso.refl _, fun X Y => ?_⟩
    change ((f.comparison.μ X Y).hom ≫ f.equiv.functor.map (𝟙 _)) ≫ 𝟙 _ =
      A.map (𝟙 _) (𝟙 _) ≫ (f.comparison.μ X Y).hom
    rw [A.map_id, f.equiv.functor.map_id, comp_id, comp_id, id_comp])
  (fun a => by
    let f : Strong A A := Quotient.out a
    change a * of f.symm = 1
    rw [← show of f = a from Quotient.out_eq a, of_mul]
    exact (of_eq _ _).mpr f.counit)

theorem of_symm (f : Strong A A) : of f.symm = (of f)⁻¹ :=
  eq_inv_of_mul_eq_one_right ((of_eq _ _).mpr f.counit)

/-- Forget coherence and the choice of tensorator. -/
def forget (A : TensorReassociation C) : TensorAut A →* ProductAut A where
  toFun := Quotient.map Strong.forget fun _ _ h => ⟨h.choose⟩
  map_one' := (ProductAut.of_eq _ _).mpr ⟨Iso.refl _⟩
  map_mul' a b := Quotient.inductionOn₂ a b fun _ _ => (ProductAut.of_eq _ _).mpr ⟨Iso.refl _⟩

theorem forget_of (f : Strong A A) : forget A (of f) = ProductAut.of f.forget := rfl

/-- A representative with its underlying functor literally equal to the identity. -/
def fixed (p : A.Comparison A (𝟭 C)) : TensorAut A :=
  of ⟨CategoryTheory.Equivalence.refl, p⟩

theorem fixed_eq (p q : A.Comparison A (𝟭 C)) :
    fixed p = fixed q ↔ ∃ a, Intertwines p q a := by
  rw [fixed, fixed, of_eq]
  exact ⟨fun ⟨a,h⟩ => ⟨.of a,h⟩, fun ⟨a,h⟩ => ⟨a.asIso,h⟩⟩

theorem fixed_mul (p q : A.Comparison A (𝟭 C)) :
    fixed (q.comp p) = fixed p * fixed q := by
  refine (of_eq _ _).mpr ⟨Iso.refl _, fun X Y => ?_⟩
  change _ ≫ 𝟙 _ = A.map (𝟙 _) (𝟙 _) ≫ _
  rw [comp_id, A.map_id, id_comp]
  rfl

/-- Exactness on representatives, without assuming the associator coherent. -/
theorem mem_ker (a : TensorAut A) :
    a ∈ (forget A).ker ↔ ∃ p : A.Comparison A (𝟭 C), a = fixed p := by
  refine Quotient.inductionOn a fun f => ?_
  constructor
  · intro h
    obtain ⟨e⟩ := (ProductAut.of_eq f.forget (.refl A)).mp h
    refine ⟨transport f.comparison e, (of_eq _ _).mpr ⟨e, fun X Y => ?_⟩⟩
    exact (transported_eq _ _ _ _).symm
  · rintro ⟨p,h⟩
    rw [h]
    exact (ProductAut.of_eq _ _).mpr ⟨Iso.refl _⟩

end TensorAut

end CatLib.Twisting
