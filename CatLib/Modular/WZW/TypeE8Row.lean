/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:57:25 +08:00
-/
module

public import CatLib.Modular.WZW.AdjointSummands
public import CatLib.Modular.WZW.ProbeIsolation

/-! # Labeling the indecomposable summands of an E₈ adjoint product -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k

variable (a : Weight E₈ k)

/-- Every summand lies in the closed alcove, except possibly the
one carrying the highest tensor. At the last level this outer
summand is assigned the folded label of the starting module. -/
structure Row where
  n : ℕ
  obj : Fin n → C
  ind : ∀ i, Indecomposable (obj i)
  iso : (a.integrableModule ⊗ (adjoint hk).integrableModule) ≅ ⨁ obj
  label : Fin n → W
  piece : ∀ i, Nonempty (obj i ≅ (label i).closedModule (K)) ∨
    E₈.level a.val = k ∧ label i = closedLabel a ∧
      (iso.hom ≫ biproduct.π obj i).hom.val.hom.hom (a.alcoveVector ⊗ₜ[ℂ] (adjoint hk).alcoveVector) ≠ 0

theorem label_pieces {n : ℕ} (Y : Fin n → C) (d : ∀ i, Indecomposable (Y i))
    (e : (a.integrableModule ⊗ (adjoint hk).integrableModule) ≅ ⨁ Y) (i : Fin n) :
    ∃ x : W, Nonempty (Y i ≅ x.closedModule (K)) ∨
      E₈.level a.val = k ∧ x = closedLabel a ∧
        (e.hom ≫ biproduct.π Y i).hom.val.hom.hom (a.alcoveVector ⊗ₜ[ℂ] (adjoint hk).alcoveVector) ≠ 0 := by
  by_cases h : BoundedAbove (Y i) (k+1)
  · have : FiniteDimensional ℂ (End (Y i)) := End.linearEquiv.symm.finiteDimensional
    have : Simple (Y i) := (image_simple_or_zero ℂ (𝟭 _) (d i)
      (h.semisimple_closed (K))).resolve_right (d i).1
    obtain ⟨x,u⟩ := h.simple_closed (K)
    exact ⟨x,Or.inl u⟩
  have ha : E₈.level a.val = k := by
    by_contra he
    have hb : BoundedAbove (V).integrableModule 2 :=
      (show BoundedAbove (V).integrableModule (E₈.level (V).val) from
        (V).integrable_level).mono (adjoint_level hk).le
    have hc : BoundedAbove a.integrableModule (E₈.level a.val) := a.integrable_level
    exact h (((hc.tensor hb).mono (by have := a.property; omega)).of_mono
      (biproduct.ι Y i ≫ e.inv))
  obtain ⟨u,hu⟩ := a.adjoint_outer_mono (V) rfl (biproduct.ι Y i ≫ e.inv) h
  refine ⟨closedLabel a,Or.inr ⟨ha,rfl,?_⟩⟩
  have hu' : u ≠ 0 := fun eq => (a.alcoveVector_highest.tensor (V).alcoveVector_highest).ne_zero
    (by rw [← hu,eq,map_zero])
  rw [← hu]
  have eq : (biproduct.ι Y i ≫ e.inv) ≫ (e.hom ≫ biproduct.π Y i) = 𝟙 (Y i) := by simp
  exact fun hz => hu' ((congrArg (fun f : Y i ⟶ Y i => f.hom.val.hom.hom u) eq).symm.trans hz)

def ofDecomposition {n : ℕ} (Y : Fin n → C) (d : ∀ i, Indecomposable (Y i))
    (e : (a.integrableModule ⊗ (adjoint hk).integrableModule) ≅ ⨁ Y) : Row hk a where
  n := n
  obj := Y
  ind := d
  iso := e
  label i := (label_pieces hk a Y d e i).choose
  piece i := (label_pieces hk a Y d e i).choose_spec

theorem row_nonempty : Nonempty (Row hk a) := by
  obtain ⟨n,Y,d,⟨e⟩⟩ := (LocallyFinite.finite_length ℂ (a.integrableModule ⊗ (adjoint hk).integrableModule)).exists_indecomposable_decomposition
  exact ⟨ofDecomposition hk a Y d e⟩

namespace Row
variable {a hk} (r : Row hk a) (i : Fin r.n)

def retract : Retract (r.obj i) (a.integrableModule ⊗ (adjoint hk).integrableModule) where
  i := biproduct.ι r.obj i ≫ r.iso.inv
  r := r.iso.hom ≫ biproduct.π r.obj i
  retract := by simp

def Outer : Prop := E₈.level a.val = k ∧
    (r.iso.hom ≫ biproduct.π r.obj i).hom.val.hom.hom
      (a.alcoveVector ⊗ₜ[ℂ] (adjoint hk).alcoveVector) ≠ 0

theorem outer_highest (h : r.Outer i) :
    GradedHighest a.adjointSum.val (r.obj i).obj
      ((r.iso.hom ≫ biproduct.π r.obj i).hom.val.hom.hom
        (a.alcoveVector ⊗ₜ[ℂ] (adjoint hk).alcoveVector)) :=
  (a.alcoveVector_highest.tensor (adjoint hk).alcoveVector_highest).map _ h.2

theorem outer_unique {j : Fin r.n} (h : r.Outer i) (h' : r.Outer j) : i = j := by
  by_contra ne
  have hn : ¬ BoundedAbove (r.obj i) (k+1) := by
    intro le
    have e : E₈.signedLevel a.adjointSum.degree ≤ ((k+1 : ℕ) : ℤ) := by
      obtain ⟨j,hj⟩ := degree_of_proj (r.obj i) (r.outer_highest i h).proj h.2
      rw [← show (r.obj i).obj.p.degree j = a.adjointSum.degree from hj]
      exact le j
    change E₈.signedLevel (fun l => (a.adjointSum.val l : ℤ)) ≤ _ at e
    rw [signedLevel_cast, a.adjointSum_level h.1] at e
    omega
  obtain ⟨u,hu⟩ := a.adjoint_outer_mono (adjoint hk) rfl (r.retract i).i hn
  apply h'.2
  rw [← hu]
  have eq : (r.retract i).i ≫ (r.iso.hom ≫ biproduct.π r.obj j) = 0 := by
    simp [retract,biproduct.ι_π_ne r.obj ne]
  exact congrArg (fun f : r.obj i ⟶ r.obj j => f.hom.val.hom.hom u) eq

theorem ordinary (h : ¬ r.Outer i) :
    Nonempty (r.obj i ≅ (r.label i).closedModule (K)) :=
  (r.piece i).resolve_right fun g => h ⟨g.1,g.2.2⟩

theorem off_diagonal (h : r.label i ≠ closedLabel a) :
    Nonempty (r.obj i ≅ (r.label i).closedModule (K)) :=
  (r.piece i).resolve_right fun g => h g.2.1

end Row

end CatLib.WZW.TypeE8
