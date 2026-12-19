/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:21:04 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneSemisimpleTarget

/-! # Detecting faithfulness on simple exterior pairs -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
universe v
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- An additive functor out of a semisimple category is faithful if
it sends no simple to zero. -/
theorem Semisimple.faithful_on_simples (F : C ⥤ D) [F.Additive]
    (ss : ∀ X : C, IsFiniteSemisimple X)
    (h : ∀ i : SimpleClass C, ¬ IsZero (F.obj i.rep)) : F.Faithful := by
  constructor
  intro X Y f g eq
  apply sub_eq_zero.mp
  have w : F.map (f - g) = 0 := by rw [F.map_sub,eq,sub_self]
  apply Semisimple.map_ext_simple (𝟭 C) (ss X)
  intro i a
  obtain ⟨n,v,⟨e⟩⟩ := (ss Y).exists_rep_decomposition
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro j
  simp only [Category.assoc,comp_zero,zero_comp]
  by_contra z
  let t := a ≫ (f - g) ≫ e.hom ≫ biproduct.π (fun r => (v r).rep) j
  let : IsIso t := isIso_of_hom_simple z
  have ht : F.map t = 0 := by simp only [t,CategoryTheory.Functor.map_comp,w,comp_zero,zero_comp]
  exact h i (IsZero.of_mono_eq_zero _ ht)

section
variable {k : Type v} [Field k] [IsAlgClosed k] {M N P : Type*}
    [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] [FiniteAbelianCategory k P]
    (T : DeligneTensorProduct.{v,v+1} k M N P)

/-- In particular, it suffices to test simple pairs in a Deligne product. -/
theorem DeligneTensorProduct.faithful_on_pairs
    (m : ∀ X : M, IsFiniteSemisimple X) (n : ∀ X : N, IsFiniteSemisimple X)
    (F : P ⥤ D) [F.Additive]
    (h : ∀ (i : SimpleClass M) (j : SimpleClass N),
      ¬ IsZero (F.obj (T.tensor.obj.obj (i.rep,j.rep)))) : F.Faithful := by
  apply Semisimple.faithful_on_simples F (T.target_semisimple m n)
  intro p z
  obtain ⟨i,j,⟨e⟩⟩ := T.exists_iso_simpleExterior m n p.rep
  exact h i j (z.of_iso (F.mapIso e))

end

end CatLib
