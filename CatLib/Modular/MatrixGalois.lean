/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:55:35 +08:00
-/
module

public import CatLib.Modular.MatrixClasses
public import CatLib.Classification.Modular.GaloisRows

/-! # Simultaneous field conjugation of a pair of modular matrices

A single automorphism acts on both arrays. The vacuum and fusion
coefficients are unchanged. The action on numerical classes agrees
with scalar conjugation on the ribbon categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem ModularDatum.JointRealizable.conjugate {I : Type*} {u : I}
    {S : Matrix I I ℂ} {T : I → ℂ} (h : JointRealizable u S T) (σ : ℂ ≃+* ℂ) :
    JointRealizable u (S.map σ) (σ ∘ T) := by
  obtain ⟨C,c,b,r,e,hm,hu,a,t⟩ := h
  have m := (conjugate_isModular_iff r σ).mpr hm
  have f (i j : I) := (conjugate_sMatrix r σ (e i) (e j)).trans (congrArg σ (a i j))
  have g (i : I) := (conjugate_twistScalar r σ (e i)).trans (congrArg σ (t i))
  let := FusionCategory.conjugate (C := C) σ
  let := BraidedFusionCategory.ofExisting ℂ C
  exact ⟨C,c,inferInstance,r,e,m,hu,f,fun i => (g i).trans (map_inv₀ σ _)⟩

variable {n : ℕ}

namespace RealizedMatrices

def conjugate (A : RealizedMatrices n) (σ : ℂ ≃+* ℂ) : RealizedMatrices n :=
  ⟨A.vacuum,A.S.map σ,σ ∘ A.T,A.realized.conjugate σ⟩

def onClasses (σ : ℂ ≃+* ℂ) : Classes n → Classes n :=
  Quotient.map (fun A => A.conjugate σ) fun _ _ ⟨p,f,a,t⟩ =>
    ⟨p,f,fun i j => congrArg σ (a i j),fun i => congrArg σ (t i)⟩

abbrev GaloisOrbit (n : ℕ) := GaloisRelated (onClasses (n := n))

theorem galoisOrbit_mk (A B : RealizedMatrices n) :
    GaloisOrbit n (Quotient.mk _ A) (Quotient.mk _ B) ↔
      ∃ (σ : ℂ ≃+* ℂ) (p : Equiv.Perm (Fin n)), p A.vacuum = B.vacuum ∧
        (∀ i j, A.S i j = σ (B.S (p i) (p j))) ∧ ∀ i, A.T i = σ (B.T (p i)) :=
  exists_congr fun _ => Quotient.eq

end RealizedMatrices

namespace ModularRankModel

theorem matrixClass_onRibbon (σ : ℂ ≃+* ℂ) (x : Classes.{1} n) :
    matrixClass (onRibbon σ x) = RealizedMatrices.onClasses σ (matrixClass x) := by
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  apply Quotient.sound
  change (X.conjugate σ).matrices.Relabels (X.matrices.conjugate σ)
  refine ⟨Equiv.refl _,rfl,?_,?_⟩
  · exact fun i j => conjugate_sMatrix X.twist σ (X.numbering i) (X.numbering j)
  · intro i
    exact (congrArg Inv.inv (conjugate_twistScalar X.twist σ (X.numbering i))).trans
      (map_inv₀ σ _).symm

end ModularRankModel
end CatLib
