/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.FDRepSemisimple
public import CatLib.HopfAlgebra.Irreducible
public import Mathlib.LinearAlgebra.Contraction

@[expose] public section
/-! # Full actions on families of finite-dimensional representations -/

namespace Hopf
open CategoryTheory TensorProduct
open scoped TensorProduct

/-- A representation onto all endomorphisms of a nonzero space is irreducible. -/
theorem isIrreducibleRep_of_surjective {k A V : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Nontrivial V] {π : A →ₐ[k] Module.End k V}
    (h : Function.Surjective π) : IsIrreducibleRep π := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  refine Or.inr (Submodule.eq_top_iff'.2 fun v => ?_)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hw0
  obtain ⟨a, ha⟩ := h (φ.smulRight v)
  have := hW a w hw
  rwa [ha, LinearMap.smulRight_apply, hφ, one_smul] at this

/-- An element acting as one on `M` and as zero on a nonzero `M'` separates their classes. -/
theorem isEmpty_iso_of_separated {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {M M' : Hopf.FDRep k A} [Nontrivial M'.V] {a : A} (h1 : M.ρ a = 1) (h0 : M'.ρ a = 0) :
    IsEmpty (M ≅ M') := ⟨fun i => by
  obtain ⟨w, hw⟩ := exists_ne (0 : M'.V)
  let e := i.symm
  have he := LinearMap.congr_fun (e.hom.2 a) w
  rw [h1, h0, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
    Module.End.one_apply] at he
  exact hw ((FDRep.bijective_of_isIso e.hom).1 (by rw [map_zero]; exact he.symm))⟩

/-- Two surjective representations give a surjective one on the tensor product. -/
theorem surjective_extTensorRep {k A B V W : Type*} [Field k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup W]
    [Module k W] [Module.Finite k W] {π : A →ₐ[k] Module.End k V} {σ : B →ₐ[k] Module.End k W}
    (hπ : Function.Surjective π) (hσ : Function.Surjective σ) :
    Function.Surjective (extTensorRep π σ) := by
  intro f
  obtain ⟨z, rfl⟩ := (homTensorHomEquiv k V W V W).surjective f
  obtain ⟨y, rfl⟩ := TensorProduct.map_surjective
    (g := π.toLinearMap) hπ (g' := σ.toLinearMap) hσ z
  refine ⟨y, ?_⟩
  rw [homTensorHomEquiv_apply]
  induction y using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

namespace FDRep
variable {k A B ι : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- External tensor product for two possibly different algebras. -/
noncomputable def external (V : FDRep k A) (W : FDRep k B) : FDRep k (A ⊗[k] B) where
  V := V.V ⊗[k] W.V
  ρ := extTensorRep V.ρ W.ρ

theorem external_nontrivial (V : FDRep k A) (W : FDRep k B) [Nontrivial V.V] [Nontrivial W.V] :
    Nontrivial (external V W).V := by
  change Nontrivial (V.V ⊗[k] W.V)
  apply Module.nontrivial_of_finrank_pos (R := k)
  rw [Module.finrank_tensorProduct]
  exact Nat.mul_pos Module.finrank_pos Module.finrank_pos

variable {V : ι → FDRep k A} {W : ι → FDRep k B}
  (hv : ∀ f : ∀ i, Module.End k (V i).V, ∃ a, ∀ i, (V i).ρ a = f i)
  (hw : ∀ i, Function.Surjective (W i).ρ)

include hv

theorem surjective_of_joint (i : ι) : Function.Surjective (V i).ρ := by
  classical
  intro f
  obtain ⟨a, ha⟩ := hv (Pi.single i f)
  exact ⟨a, (ha i).trans (Pi.single_eq_same _ _)⟩

theorem separated_of_joint {i j : ι} (h : i ≠ j) :
    ∃ a, (V i).ρ a = 1 ∧ (V j).ρ a = 0 := by
  classical
  obtain ⟨a, ha⟩ := hv (Pi.single i 1)
  exact ⟨a, (ha i).trans (Pi.single_eq_same _ _), (ha j).trans (Pi.single_eq_of_ne h.symm _)⟩

theorem pairwise_of_joint [∀ i, Nontrivial (V i).V] :
    Pairwise fun i j => IsEmpty (V i ≅ V j) := by
  intro i j h
  obtain ⟨_, h₁, h₀⟩ := separated_of_joint hv h
  exact isEmpty_iso_of_separated h₁ h₀

include hw in
/-- A pair of full actions gives a multiplicity-free family of simple
external tensor products. -/
theorem external_of_joint [∀ i, Nontrivial (V i).V] [∀ i, Nontrivial (W i).V] :
    (∀ i, IsIrreducibleRep (external (V i) (W i)).ρ) ∧
      Pairwise fun i j => IsEmpty (external (V i) (W i) ≅ external (V j) (W j)) := by
  have h (i : ι) := external_nontrivial (V i) (W i)
  constructor
  · intro i
    exact isIrreducibleRep_of_surjective (π := (external (V i) (W i)).ρ)
      (surjective_extTensorRep (surjective_of_joint hv i) (hw i))
  · intro i j hij
    obtain ⟨a, h₁, h₀⟩ := separated_of_joint hv hij
    refine isEmpty_iso_of_separated (a := a ⊗ₜ[k] 1) ?_ ?_
    · change TensorProduct.map ((V i).ρ a) ((W i).ρ 1) = 1
      rw [h₁, map_one, TensorProduct.map_one]
    · change TensorProduct.map ((V j).ρ a) ((W j).ρ 1) = 0
      rw [h₀, TensorProduct.map_zero_left]

end FDRep
end Hopf
