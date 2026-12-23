/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:20:16 +08:00
-/
module

public import CatLib.Models.WZW.WittGeneration.LevelOne

/-! # A quadratic residue test for type A level-one embeddings -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Generation
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter DynkinType
open Signature Signature.Pointed
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false

open ALevelOne

theorem square {p r j : ℕ} (hp : 0 < p) (hr : 0 < r)
    (h : scalarA p 1 = scalarA (p*r) j) : IsSquare (r : ZMod p) := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have e : (r:ℤ)*((p:ℤ)-1) = j*((p:ℤ)*r-j) + k*2*p*r := by
    apply Int.cast_injective (α:=ℂ)
    push_cast at hk ⊢
    have a : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have b : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    field_simp at hk
    linear_combination hk
  have t := congrArg (Int.castRingHom (ZMod p)) e
  simp at t
  exact ⟨j,by simpa [sq] using t⟩

def Spectrum (X : Witt.Model ℂ) (N : ℕ) : Prop :=
  IsPointedTensorCategory (C := X.C) ∧ fusionGlobalFPDim (C:=X.C) ℂ = N ∧
    ∃ l : ZMod N ≃ SimpleClass X.C, ∀ i, (β_ (l i).rep (l i).rep).hom =
      scalarA N i.val • 𝟙 _

theorem spectrum (n : ℕ) [NeZero n] : Spectrum (levelOne n) (n+1) := by
  refine ⟨pointed n,order n,(degree n).symm.trans (quantumModel (.A n (NeZero.pos n)) 1).labels,?_⟩
  intro i
  have u := crossing n ((degree n).symm i)
  rw [Equiv.apply_symm_apply] at u
  exact u

theorem embedding_test {p r : ℕ} (hp : 1 < p) (hr : 0 < r)
    {X Y : Witt.Model ℂ} (x : Spectrum X p) (y : Spectrum Y (p*r))
    (F : X.C ⥤ Y.C) [F.Linear ℂ] [F.Braided] :
    IsSquare (r : ZMod p) := by
  obtain ⟨l,c⟩ := x.2.2
  obtain ⟨t,d⟩ := y.2.2
  let V := (l 1).rep
  have u := c 1
  rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp] at u
  let := FusionCategory.simpleUnit (C:=Y.C) ℂ
  let inv := (x.1 V inferInstance).map F
  let : Simple (F.obj V) := inv.simple
  let : Simple (F.obj V ⊗ F.obj V) := (inv.tensor inv).simple
  obtain ⟨b,e⟩ := t.surjective (SimpleClass.of (F.obj V))
  let i := (SimpleClass.of_eq_iff.mp ((SimpleClass.of_rep _).trans e)).some
  have v := smul_left_injective ℂ (id_nonzero (F.obj V ⊗ F.obj V))
    ((PointedBraiding.self_map F u).symm.trans (PointedBraiding.self_iso i.symm (d b)))
  exact square (by omega) hr v

theorem nonresidue {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    ∃ r : ℕ, 1 < r ∧ r < p ∧ ¬ IsSquare (r : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,h⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rwa [ringChar.eq (ZMod p) p])
  have a : x.val ≠ 0 := fun e => h (by rw [(ZMod.val_eq_zero _).mp e]; exact ⟨0,by simp⟩)
  have b : x.val ≠ 1 := fun e => h (by rw [← ZMod.natCast_zmod_val x,e,Nat.cast_one]; exact ⟨1,by simp⟩)
  exact ⟨x.val,by omega,x.val_lt,by rwa [ZMod.natCast_zmod_val]⟩

end CatLib.WZW.Generation
