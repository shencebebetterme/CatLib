/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:06:48 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.RightBending
public import CatLib.TwoCategory.StateSum.Pivotal.Surface
import CatLib.TensorCategory.Semisimple.SemisimpleDuality

/-! # Simple folds and nonvanishing planar traces

Taking a mate preserves simplicity of a strand. For a simple object,
bending its identity strand in either direction gives a simple cup.
Compatible adjunctions identify the corresponding caps as simple strands
as well. Neither statement assumes sphericality.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Gray
variable {B : Type*} [Bicategory B] {A X : B}

/-- Mating a coupon is linear over the ground field. -/
def conjugateLinearEquiv (k : Type*) [Field k] [∀ X Y : B, Preadditive (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B]
    {f g : A ⟶ X} {r s : X ⟶ A} (a : Bicategory.Adjunction g s)
    (b : Bicategory.Adjunction f r) : (f ⟶ g) ≃ₗ[k] (s ⟶ r) where
  toEquiv := conjugateEquiv a b
  map_add' u v := by
    change conjugateEquiv a b (u + v) = conjugateEquiv a b u + conjugateEquiv a b v
    simp only [conjugateEquiv_apply', LocallyAdditive.add_whiskerRight,
      LocallyAdditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' z u := by
    change conjugateEquiv a b (z • u) = z • conjugateEquiv a b u
    simp only [conjugateEquiv_apply', LocallyLinear.smul_whiskerRight,
      LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

variable (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]

include k in
/-- In locally finite semisimple hom categories, adjoint strands are simple
simultaneously since their endomorphism spaces have the same dimension. -/
theorem simple_iff_adjoint {f : A ⟶ X} {r : X ⟶ A} (a : Bicategory.Adjunction f r) :
    Simple f ↔ Simple r := by
  let := LocallyFiniteSemisimple.finite (k := k) A X
  let := LocallyFiniteSemisimple.finite (k := k) X A
  have e := (conjugateLinearEquiv k a a).finrank_eq
  constructor
  · intro h
    exact (LocallyFiniteSemisimple.semisimple (k := k) r).simple_of_end_finrank_one k
      (e.symm.trans (finrank_endomorphism_simple_eq_one k f))
  · intro h
    exact (LocallyFiniteSemisimple.semisimple (k := k) f).simple_of_end_finrank_one k
      (e.trans (finrank_endomorphism_simple_eq_one k r))

namespace StateSum

/-- A simple strand ending at a simple object has nonzero right dimension. -/
theorem Planar.right_id_ne_zero (P : Planar B) [SimpleObject X] (f : A ⟶ X) [Simple f] :
    scalar k X ((P.dual f).right (𝟙 f)) ≠ 0 := by
  let d := P.dual f
  let := LocallyFiniteSemisimple.finite (k := k) X A
  let := (simple_iff_adjoint k d.out).mp (inferInstanceAs (Simple f))
  obtain ⟨v, hv⟩ := d.flip.exists_return k (𝟙 d.star) (id_nonzero _)
  obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id k v
  have h : r • d.right (𝟙 f) = 𝟙 (𝟙 X) := by
    rw [Category.comp_id, ← hr] at hv
    simpa only [Ambi.flip, Ambi.left, Ambi.right, LocallyLinear.smul_whiskerRight,
      id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul] using hv
  intro z
  have eq : (P.dual f).right (𝟙 f) = 0 := (scalar k X).injective (z.trans (map_zero _).symm)
  exact id_nonzero _ (h.symm.trans (by rw [show d.right (𝟙 f) = 0 from eq, smul_zero]))

namespace Surface
variable [Strict B] {G : MonoidStructure B} (S : Surface G)
    (lin : TensorLinear k G) (X : B) [SimpleObject X]

include lin in
/-- The positive evaluation `X ⊗ D ⟶ I` is simple if its adjoint is the
negative cup at the simple object `X`. -/
theorem simple_positive_ev (h : (S.planar.dual (S.positive X).ev).star ≅ (S.negative X).coev) :
    Simple (S.positive X).ev :=
  (simple_iff_adjoint k (S.planar.dual (S.positive X).ev).out).mpr
    ((Simple.iff_of_iso h).mpr ((simple_coev_iff_dual k lin (S.negative X)).mpr inferInstance))

include lin in
/-- The negative evaluation `D ⊗ X ⟶ I` is simple if its adjoint is the
positive cup at the simple object `X`. -/
theorem simple_negative_ev (h : (S.planar.dual (S.negative X).ev).star ≅ (S.positive X).coev) :
    Simple (S.negative X).ev :=
  (simple_iff_adjoint k (S.planar.dual (S.negative X).ev).out).mpr
    ((Simple.iff_of_iso h).mpr ((simple_coev_iff k lin (S.positive X)).mpr inferInstance))

end Surface
end StateSum
end CatLib.TwoCategory
