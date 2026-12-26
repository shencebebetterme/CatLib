/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:33:57 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Algebra.Group.MinimalAxioms

/-! # Linear braided equivalences and their group of classes

The group `Autᵇʳ(C)` uses composition of linear braided strong monoidal
autoequivalences up to monoidal natural isomorphism. This is the target of
the central action of the Brauer–Picard group in ENO, *Fusion categories
and homotopy theory*, Theorem 1.1.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
section Inverse
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]

/-- The chosen monoidal structure on the inverse can be arbitrary, provided
the counit is monoidal. This applies in particular to equivariantizations. -/
@[instance_reducible] def inverseBraidedOfCounit (e : C ≌ D) [e.functor.Braided]
    [e.inverse.Monoidal] [e.counitIso.hom.IsMonoidal] : e.inverse.Braided := by
  letI : e.counitIso.symm.hom.IsMonoidal := inferInstanceAs e.counitIso.inv.IsMonoidal
  letI : (e.inverse ⋙ e.functor).LaxBraided := Functor.LaxBraided.ofNatIso e.counitIso.symm
  refine { (inferInstance : e.inverse.Monoidal) with braided := ?_ }
  intro X Y
  apply e.functor.map_injective
  apply (cancel_epi (μ e.functor (e.inverse.obj X) (e.inverse.obj Y))).mp
  simp only [Functor.map_comp, Functor.LaxBraided.braided_assoc]
  have h := Functor.LaxBraided.braided (F := e.inverse ⋙ e.functor) X Y
  change (_ ≫ e.functor.map (μ e.inverse X Y)) ≫ _ = _ ≫ _ ≫ e.functor.map (μ e.inverse Y X) at h
  simpa only [Category.assoc, Functor.comp_obj, Functor.comp_map] using h

/-- The monoidal quasi-inverse of a braided equivalence preserves the braiding.
The inverse is equipped with the canonical tensor structure. -/
@[instance_reducible] def inverseBraided (e : C ≌ D) [e.functor.Braided] :
    letI := e.inverseMonoidal
    e.inverse.Braided := by
  letI := e.inverseMonoidal
  letI : e.counitIso.hom.IsMonoidal := inferInstanceAs e.counit.IsMonoidal
  exact inverseBraidedOfCounit e

end Inverse

variable (k : Type*) [CommSemiring k] (C D : Type*) [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]

/-- A `k`-linear braided tensor equivalence packages an actual equivalence
`F : C ≌ D` and its coherent tensor and braiding comparisons. -/
structure LinearBraidedEquivalence where
  equiv : C ≌ D
  [braided : equiv.functor.Braided]
  [additive : equiv.functor.Additive]
  [linear : equiv.functor.Linear k]

attribute [instance] LinearBraidedEquivalence.braided LinearBraidedEquivalence.additive LinearBraidedEquivalence.linear

namespace LinearBraidedEquivalence
variable {k C D}
variable {E : Type*} [Category* E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear k E]

/-- Reversing both braidings sends the equation for `c_{Y,X}` to that
for `c_{Y,X}⁻¹`, with the same functor and the same tensorator. -/
def reverse (e : LinearBraidedEquivalence k C D) :
    letI := reverseBraiding C
    letI := reverseBraiding D
    LinearBraidedEquivalence k C D := by
  let E := e.equiv
  let F := E.functor
  let mon : F.Monoidal := inferInstanceAs e.equiv.functor.Monoidal
  have add : F.Additive := e.additive
  have lin : F.Linear k := e.linear
  have w (X Y : C) : μ F X Y ≫ F.map (β_ Y X).inv = (β_ (F.obj Y) (F.obj X)).inv ≫ μ F Y X := by
    apply (cancel_mono (F.map (β_ Y X).hom)).mp
    rw [Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id,
      Category.assoc, Functor.LaxBraided.braided, Iso.inv_hom_id_assoc]
  letI := reverseBraiding C
  letI := reverseBraiding D
  exact { equiv := E, braided := { mon with braided := w }, additive := add, linear := lin }

/-- The identity braided equivalence sends `X` to `X`. -/
def refl : LinearBraidedEquivalence k C C where
  equiv := CategoryTheory.Equivalence.refl
  braided := inferInstanceAs (𝟭 C).Braided
  additive := inferInstanceAs (𝟭 C).Additive
  linear := inferInstanceAs ((𝟭 C).Linear k)

/-- Composition sends `X` to `G(F(X))`. -/
def trans (F : LinearBraidedEquivalence k C D) (G : LinearBraidedEquivalence k D E) :
    LinearBraidedEquivalence k C E where
  equiv := F.equiv.trans G.equiv
  braided := inferInstanceAs (F.equiv.functor ⋙ G.equiv.functor).Braided
  additive := inferInstanceAs (F.equiv.functor ⋙ G.equiv.functor).Additive
  linear := inferInstanceAs ((F.equiv.functor ⋙ G.equiv.functor).Linear k)

/-- The quasi-inverse uses the adjoint tensor structure and the inverse braiding square. -/
def symm (F : LinearBraidedEquivalence k C D) : LinearBraidedEquivalence k D C where
  equiv := F.equiv.symm
  braided := inverseBraided F.equiv
  additive := inferInstanceAs F.equiv.inverse.Additive
  linear := inferInstanceAs (F.equiv.inverse.Linear k)

/-- Two equivalences represent the same class if `F ≅ G` by a monoidal natural isomorphism. -/
def Isomorphic (F G : LinearBraidedEquivalence k C D) : Prop :=
  ∃ e : F.equiv.functor ≅ G.equiv.functor, e.hom.IsMonoidal

instance setoid : Setoid (LinearBraidedEquivalence k C D) where
  r := Isomorphic
  iseqv := {
    refl F := ⟨Iso.refl _, inferInstanceAs (NatTrans.IsMonoidal (𝟙 F.equiv.functor))⟩
    symm := by rintro _ _ ⟨e, h⟩; exact ⟨e.symm, inferInstanceAs (NatTrans.IsMonoidal e.inv)⟩
    trans := by
      rintro _ _ _ ⟨e, h⟩ ⟨f, j⟩
      exact ⟨e ≪≫ f, inferInstanceAs (NatTrans.IsMonoidal (e.hom ≫ f.hom))⟩ }

theorem Isomorphic.trans_comp {F F' : LinearBraidedEquivalence k C D}
    {G G' : LinearBraidedEquivalence k D E} (u : F.Isomorphic F') (v : G.Isomorphic G') :
    (F.trans G).Isomorphic (F'.trans G') := by
  obtain ⟨a, ha⟩ := u
  obtain ⟨b, hb⟩ := v
  exact ⟨Functor.isoWhiskerRight a G.equiv.functor ≪≫ Functor.isoWhiskerLeft F'.equiv.functor b,
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight a.hom _ ≫ Functor.whiskerLeft _ b.hom))⟩
end LinearBraidedEquivalence

/-- The group of `k`-linear braided tensor autoequivalences modulo monoidal
natural isomorphism, with product `[F][G] = [F ∘ G]`. -/
def BraidedAutEquivClass := Quotient (LinearBraidedEquivalence.setoid (k := k) (C := C) (D := C))

namespace BraidedAutEquivClass
variable {k C}
local notation "A" => BraidedAutEquivClass k C

/-- Take the isomorphism class of a braided autoequivalence. -/
def of (F : LinearBraidedEquivalence k C C) : A := Quotient.mk _ F

theorem of_eq_iff {F G : LinearBraidedEquivalence k C C} : of F = of G ↔ F.Isomorphic G := Quotient.eq

instance : One A := ⟨of LinearBraidedEquivalence.refl⟩
instance : Mul A := ⟨Quotient.map₂ (fun F G => G.trans F) (fun _ _ h _ _ j => j.trans_comp h)⟩
instance : Inv A := ⟨fun x => of (Quotient.out x).symm⟩

theorem of_mul (F G : LinearBraidedEquivalence k C C) : of F * of G = of (G.trans F) := rfl

instance : Group A := Group.ofLeftAxioms
  (by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun F G H => of_eq_iff.mpr ?_
    exact ⟨(Functor.associator H.equiv.functor G.equiv.functor F.equiv.functor).symm,
      inferInstanceAs (NatTrans.IsMonoidal (Functor.associator H.equiv.functor G.equiv.functor F.equiv.functor).inv)⟩)
  (by
    intro a
    refine Quotient.inductionOn a fun F => of_eq_iff.mpr ?_
    exact ⟨F.equiv.functor.rightUnitor, inferInstanceAs (NatTrans.IsMonoidal F.equiv.functor.rightUnitor.hom)⟩)
  (by
    intro a
    let F := Quotient.out a
    change of F.symm * a = 1
    rw [← show of F = a from Quotient.out_eq a, of_mul]
    apply of_eq_iff.mpr
    let := F.equiv.inverseMonoidal
    let : F.equiv.unitIso.hom.IsMonoidal := inferInstanceAs F.equiv.unit.IsMonoidal
    exact ⟨F.equiv.unitIso.symm, inferInstanceAs (NatTrans.IsMonoidal F.equiv.unitIso.inv)⟩)

@[simp] theorem of_symm (F : LinearBraidedEquivalence k C C) : of F.symm = (of F)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply of_eq_iff.mpr
  let := F.equiv.inverseMonoidal
  let : F.equiv.unitIso.hom.IsMonoidal := inferInstanceAs F.equiv.unit.IsMonoidal
  exact ⟨F.equiv.unitIso.symm, inferInstanceAs (NatTrans.IsMonoidal F.equiv.unitIso.inv)⟩

end BraidedAutEquivClass
end CatLib
