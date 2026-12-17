/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.Grothendieck

/-! # The tensor unit in the fusion rules -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical
namespace CatLib

universe w v u
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- A nonzero simple retract `S` of `X` exhausts `X` if all endomorphisms of `X` are
scalars. The projection onto the summand is a nonzero idempotent in the field. -/
theorem simple_of_scalar_retract {X S : C} [Simple S]
    (scalars : Function.Bijective (algebraMap k (End X)))
    (i : S ⟶ X) (p : X ⟶ S) (hi : i ≫ p = 𝟙 S) : Simple X := by
  let e : End X := .of (p ≫ i)
  have h : e * e = e := by
    apply End.ext
    change (p ≫ i) ≫ p ≫ i = _
    simp [Category.assoc, reassoc_of% hi, e]
  obtain ⟨r, hr⟩ := scalars.surjective e
  have hr' : r * r = r := scalars.injective (by simpa only [map_mul, hr] using h)
  have h01 : r = 0 ∨ r = 1 := by
    apply (mul_eq_zero.mp (show r * (r - 1) = 0 by rw [mul_sub, hr', mul_one, sub_self])).imp id
    exact sub_eq_zero.mp
  rcases h01 with rfl | rfl
  · have he : e = 0 := hr.symm.trans (map_zero _)
    have z : p ≫ i = 0 := congrArg End.asHom he
    exfalso
    apply id_nonzero S
    calc 𝟙 S = (i ≫ p) ≫ (i ≫ p) := by simp [hi]
         _ = 0 := by simp [Category.assoc, reassoc_of% z]
  · have he : e = 1 := hr.symm.trans (map_one _)
    exact Simple.of_iso (⟨p, i, congrArg End.asHom he, hi⟩ : X ≅ S)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- In finite length, a semisimple object `X` whose endomorphism algebra is `k` is simple.
A decomposition must have a summand, since the identity of `X` is nonzero. -/
theorem IsFiniteSemisimple.simple_of_scalar_end {X : C} (h : IsFiniteSemisimple X)
    (scalars : Function.Bijective (algebraMap k (End X))) : Simple X := by
  obtain ⟨n, V, hs, ⟨e⟩⟩ := h
  cases n with
  | zero =>
    exfalso
    have z : 𝟙 (⨁ V) = 0 := biproduct.hom_ext _ _ (fun j => Fin.elim0 j)
    have hz : 𝟙 X = 0 := by simpa using congrArg (fun f => e.hom ≫ f ≫ e.inv) z
    exact one_ne_zero (α := k) (scalars.injective (by simp only [map_one, map_zero]; exact End.ext hz))
  | succ n =>
    let j : Fin (n+1) := 0
    let := hs j
    exact simple_of_scalar_retract k scalars (biproduct.ι V j ≫ e.inv)
      (e.hom ≫ biproduct.π V j) (by simp)

section FusionUnit
variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

include k in
/-- The tensor unit of a fusion category is simple (semisimple case of 4.3.8).
The proof also applies over fields that are not algebraically closed. -/
theorem FusionCategory.simpleUnit : Simple (𝟙_ C) :=
  (IsMultifusionCategory.semisimple (k := k) (𝟙_ C)).simple_of_scalar_end k
    (IsTensorCategory.unit_scalars (k := k))

end FusionUnit

section HomDimensions

variable [LocallyFinite k C] [IsAlgClosed k]

/-- Schur's lemma gives multiplicity one on the diagonal of the simple classes and zero
off the diagonal. Representatives of the same class are isomorphic. -/
theorem simpleClass_hom_finrank (i j : SimpleClass C) :
    Module.finrank k (i.rep ⟶ j.rep) = if i = j then 1 else 0 := by
  rw [finrank_hom_simple_simple]
  simp [← SimpleClass.of_eq_iff]

variable [MonoidalCategory C]

/-- The left unitor identifies the fusion matrix of the tensor unit with the identity matrix. -/
theorem fusionMatrix_unit : fusionMatrix k (𝟙_ C) = 1 := by
  ext i j
  change Module.finrank k (i.rep ⟶ 𝟙_ C ⊗ j.rep) = _
  rw [(Linear.homCongr k (Iso.refl i.rep) (λ_ j.rep)).finrank_eq, simpleClass_hom_finrank]
  simp [Matrix.one_apply]

end HomDimensions

variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [IsAlgClosed k]

/-- The FP dimension of the unit in a fusion category is one. -/
theorem fusionFPDim_unit : fusionFPDim k (𝟙_ C) = 1 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Nonempty (SimpleClass C) := ⟨SimpleClass.of (𝟙_ C)⟩
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  simp [fusionFPDim, fusionMatrix_unit]

end CatLib
