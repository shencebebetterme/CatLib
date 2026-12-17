/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:40:32 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.SurvivingIndecomposables
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Lifting a simple quotient of an object in the image

Minimize the dimension of the endomorphism space among the objects
whose images map nontrivially to the given simple. This avoids assuming
finite length or abelianness for the source of the functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] [Linear k C] [∀ X : C, FiniteDimensional k (X ⟶ X)]

theorem end_dim_lt_of_biprod {X A B : C} (e : X ≅ A ⊞ B) (nz : ¬ IsZero B) :
    Module.finrank k (A ⟶ A) < Module.finrank k (X ⟶ X) := by
  let i := biprod.inl ≫ e.inv
  let p := e.hom ≫ biprod.fst
  let j := biprod.inr ≫ e.inv
  let q := e.hom ≫ biprod.snd
  have ip : i ≫ p = 𝟙 A := by simp [i,p]
  have jq : j ≫ q = 𝟙 B := by simp [j,q]
  have jp : j ≫ p = 0 := by simp [j,p]
  let L : (A ⟶ A) →ₗ[k] (X ⟶ X) := {
    toFun f := p ≫ f ≫ i
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  have inj : Function.Injective L := by
    intro f g h
    have r (a) : i ≫ L a ≫ p = a := by
      change i ≫ (p ≫ a ≫ i) ≫ p = a
      simp only [Category.assoc, ip, Category.comp_id, ← Category.assoc i p, Category.id_comp]
    exact (r f).symm.trans ((congrArg (fun b => i ≫ b ≫ p) h).trans (r g))
  apply lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective inj)
  intro eq
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj (𝟙 X)
  have z : j = 0 := by
    rw [← Category.comp_id j, ← ha]
    change j ≫ p ≫ a ≫ i = 0
    rw [← Category.assoc, jp, zero_comp]
  exact nz ((IsZero.iff_id_eq_zero B).mpr (by rw [← jq,z,zero_comp]))

variable [IsIdempotentComplete C] [Category* D] [Abelian D] (F : C ⥤ D)
    [F.Full] [F.Additive] {Y : D}

include k in
theorem exists_indecomposable_over_simple [Simple Y] (ss : ∀ U : D, IsFiniteSemisimple U)
    {P : C} (f : F.obj P ⟶ Y) (hf : f ≠ 0) :
    ∃ X : C, Indecomposable X ∧ Nonempty (F.obj X ≅ Y) := by
  classical
  let good (n : ℕ) := ∃ (X : C) (g : F.obj X ⟶ Y), g ≠ 0 ∧ Module.finrank k (X ⟶ X) = n
  have some : ∃ n, good n := ⟨_,P,f,hf,rfl⟩
  obtain ⟨X,g,hg,he⟩ := Nat.find_spec some
  have lower (A : C) (h : F.obj A ⟶ Y) (nz : h ≠ 0) :
      Module.finrank k (X ⟶ X) ≤ Module.finrank k (A ⟶ A) :=
    he ▸ Nat.find_min' some (show good _ from ⟨A,h,nz,rfl⟩)
  have ind : Indecomposable X := by
    refine ⟨fun z => hg ((F.map_isZero z).eq_of_src g 0), ?_⟩
    intro A B e
    by_contra! bad
    have h₁ := end_dim_lt_of_biprod k e bad.2
    have h₂ := end_dim_lt_of_biprod k (e ≪≫ biprod.braiding A B) bad.1
    let a := biprod.inl ≫ e.inv
    let b := biprod.inr ≫ e.inv
    have az : F.map a ≫ g = 0 := by
      by_contra ne
      exact h₁.not_ge (lower A _ ne)
    have bz : F.map b ≫ g = 0 := by
      by_contra ne
      exact h₂.not_ge (lower B _ ne)
    have total : (e.hom ≫ biprod.fst) ≫ a + (e.hom ≫ biprod.snd) ≫ b = 𝟙 X := by
      unfold a b
      rw [Category.assoc,Category.assoc,← Preadditive.comp_add,
        ← Category.assoc,← Category.assoc biprod.snd,← Preadditive.add_comp,biprod.total]
      simp
    apply hg
    rw [← Category.id_comp g, ← F.map_id, ← total, F.map_add, F.map_comp _ a, F.map_comp _ b,
      Preadditive.add_comp, Category.assoc, Category.assoc, az, bz, comp_zero, comp_zero, add_zero]
  let : FiniteDimensional k (End X) := End.linearEquiv.symm.finiteDimensional
  have : Simple (F.obj X) :=
    (image_simple_or_zero k F ind (ss _)).resolve_right fun z => hg (z.eq_of_src g 0)
  have := isIso_of_hom_simple hg
  exact ⟨X,ind,⟨asIso g⟩⟩

end CatLib
