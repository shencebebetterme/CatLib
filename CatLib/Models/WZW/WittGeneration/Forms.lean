/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:43:13 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ScalarExtension.Transport
public import CatLib.Models.WZW.WittGeneration.Natale

/-! # Affine generation over arbitrary algebraically closed fields of characteristic zero

Fix a common algebraically closed field for the two realizations. Every
complex quantum model descends to it, including its associators and braidings.
After extension, every choice of such models gives the same Witt classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Generation
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter DynkinType
open Signature Signature.Pointed
open scoped Classical ScalarExtension
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false

open Witt Witt.ChangeField
attribute [local instance] extended ScalarExtension.linear

variable (K k : Type) [Field K] [IsAlgClosed K] [CharZero K]
  [Field k] [IsAlgClosed k] [CharZero k] [Algebra K ℂ] [Algebra K k]

/-- An actual common model of the WZW category, with its complex identification. -/
structure Form (t : DynkinType) (n : ℕ) where
  base : Witt.Model K
  comparison : LinearBraidedEquivalence ℂ (model ℂ base).C (W t n)

def form (t : DynkinType) (n : ℕ) : Form K t n :=
  let Y := ofCategory ℂ (W t n) (quantumModel t n).nondegenerate
  let h := exists_form (K:=K) ℂ Y
  ⟨h.choose,h.choose_spec.some⟩

variable {K}

def Form.over {t : DynkinType} {n : ℕ} (F : Form K t n) : Witt.Model k :=
  model k F.base

theorem Form.class_eq {t : DynkinType} {n : ℕ} (F : Form K t n) :
    transport K ℂ k (quantumClass t n) = classOf (F.over k) :=
  transport_class ℂ k (X:=F.base)
    (Y:=ofCategory ℂ (W t n) (quantumModel t n).nondegenerate) F.comparison

/-- Given the embeddings, the choice of model does not affect its Witt class. -/
theorem independent {t : DynkinType} {n : ℕ} (F G : Form K t n) :
    classOf (F.over k) = classOf (G.over k) :=
  (F.class_eq k).symm.trans (G.class_eq k)

variable (F : ∀ t n, Form K t n)

def generated (P : DynkinType → ℕ → Prop) : AddSubgroup (WittGroup k) :=
  AddSubgroup.closure {x | ∃ t n, P t n ∧ x = classOf ((F t n).over k)}

def small (t : DynkinType) (n : ℕ) : Prop :=
  ((∃ m hm, t = DynkinType.A m hm) ∧ n = 1) ∨ (t = rankOne ∧ n = 2)

theorem weak_generated {X : Witt.Model k} (w : IsWeaklyGroupTheoreticalFusion k X.C) :
    classOf X ∈ generated k F small := by
  have a := weak (K:=K) k ℂ (X:=X) w
  have b : transport K k ℂ (classOf X) ∈ typeA :=
    (sup_le pointed_le (Fermionic.ising_le typeA ising)) a
  have u : typeA ≤ (generated k F small).comap (transport K ℂ k).toAddMonoidHom := by
    rw [typeA,AddSubgroup.closure_le]
    rintro _ (⟨n,hn,rfl⟩|rfl)
    · exact AddSubgroup.subset_closure ⟨_,_,Or.inl ⟨⟨n,hn,rfl⟩,rfl⟩,(F (.A n hn) 1).class_eq k⟩
    · exact AddSubgroup.subset_closure ⟨_,_,Or.inr ⟨rfl,rfl⟩,(F rankOne 2).class_eq k⟩
  have c : transport K ℂ k (transport K k ℂ (classOf X)) ∈ generated k F small := u b
  simpa only [transport,AddEquiv.trans_apply,AddEquiv.symm_apply_apply,
    AddEquiv.apply_symm_apply] using c

/-- Natale, Corollary 6.3 with all models realized over the given field. -/
theorem weak_affine_over {X : Witt.Model k} (w : IsWeaklyGroupTheoreticalFusion k X.C) :
    classOf X ∈ generated k F (fun _ n => 0 < n) := by
  apply AddSubgroup.closure_mono _ (weak_generated k F (X:=X) w)
  rintro _ ⟨t,n,p,rfl⟩
  exact ⟨t,n,by rcases p with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide,rfl⟩

/-- The subgroup for a fixed embedding of the algebraic numbers in the
ground field into the complex numbers. -/
def affineOver : AddSubgroup (WittGroup k) :=
  let ι : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  letI := ι.toRingHom.toAlgebra
  generated k (form (algebraicClosure ℚ k)) (fun _ n => 0 < n)

/-- No choice of generators, form or additional field is required as input. -/
theorem weak_over {X : Witt.Model k} (w : IsWeaklyGroupTheoreticalFusion k X.C) :
    classOf X ∈ affineOver k := by
  let ι : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let := ι.toRingHom.toAlgebra
  exact weak_affine_over k (form (algebraicClosure ℚ k)) (X:=X) w

end CatLib.WZW.Generation
