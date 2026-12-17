/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:50:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantLocalization
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.RingTheory.LocalRing.Module

/-! # Lifting a perfect pairing on a fiber

Lemma 2.4 of Hexagon 2612.01644v2 uses paired multiplicity spaces.
The two color blocks can be different. Their targets are not assumed flat.
Pull the pairing back to the finite free sources, where forming the dual
commutes with arbitrary base change. Nakayama and equality of ranks then
lift invertibility of the adjoint, giving injectivity of the original map.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalPairing
open TensorProduct Function Module IsLocalRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A F G B C : Type*} [CommRing A]
    [AddCommGroup F] [Module A F] [AddCommGroup G] [Module A G]
    [AddCommGroup B] [Module A B] [AddCommGroup C] [Module A C]

section BaseChange
variable (S : Type*) [CommRing S] [Algebra A S]

/-- Base change on both sides of a pairing, with values in the new ring. -/
def pairBaseChange (b : B →ₗ[A] C →ₗ[A] A) :
    S ⊗[A] B →ₗ[S] S ⊗[A] C →ₗ[S] S :=
  ((Dual.baseChange S).comp b).liftBaseChange S

@[simp] theorem pairBaseChange_one (b : B →ₗ[A] C →ₗ[A] A) (x : B) (y : C) :
    pairBaseChange S b (1 ⊗ₜ[A] x) (1 ⊗ₜ[A] y) = algebraMap A S (b x y) := by
  simp [pairBaseChange, Algebra.algebraMap_eq_smul_one]

theorem pairBaseChange_pullback (f : F →ₗ[A] B) (g : G →ₗ[A] C)
    (b : B →ₗ[A] C →ₗ[A] A) :
    pairBaseChange S (b.compl₁₂ f g) =
      (pairBaseChange S b).compl₁₂ (f.baseChange S) (g.baseChange S) := by
  ext
  simp

/-- The adjoint of a perfect fiber pairing between two free blocks
is the base change of the adjoint up to the dual comparison. -/
theorem adjoint_baseChange [Module.Finite A G] [Free A G]
    (b : F →ₗ[A] G →ₗ[A] A) (hb : (pairBaseChange S b).IsPerfPair) :
    Bijective (b.baseChange S) := by
  let e := (TensorProduct.isBaseChange A G S).toDualBaseChange
  have eq : e.toLinearMap.comp (b.baseChange S) = pairBaseChange S b := by
    apply (TensorProduct.isBaseChange A F S).algHom_ext
    intro x
    apply (TensorProduct.isBaseChange A G S).algHom_ext
    intro y
    simp only [TensorProduct.mk_apply]
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      pairBaseChange_one]
    exact ((TensorProduct.isBaseChange A G S).toDualBaseChange_tmul 1 (b x) y).trans
      (one_mul _)
  have h := LinearMap.IsPerfPair.bijective_left (pairBaseChange S b)
  rw [← eq] at h
  refine ⟨fun x y he => h.injective (congrArg e he), fun z => ?_⟩
  obtain ⟨x,hx⟩ := h.surjective (e z)
  exact ⟨x, e.injective hx⟩

theorem pulled_adjoint_baseChange [Module.Finite A G] [Free A G]
    (f : F →ₗ[A] B) (g : G →ₗ[A] C) (b : B →ₗ[A] C →ₗ[A] A)
    (hf : Bijective (f.baseChange S)) (hg : Bijective (g.baseChange S))
    (hb : (pairBaseChange S b).IsPerfPair) :
    Bijective ((b.compl₁₂ f g).baseChange S) := by
  apply adjoint_baseChange
  rw [pairBaseChange_pullback]
  exact LinearMap.IsPerfPair.compl₁₂ (pairBaseChange S b)
    (.ofBijective _ hf) (.ofBijective _ hg)

end BaseChange

section
variable [Free A F] [Free A G]
/-- The same rank comparison will work both in the local ring
and for the localization of a map defined on the original ring. -/
theorem finrank_eq_of_fiber (f : F →ₗ[A] G) (p : Ideal A) [p.IsMaximal]
    (hf : Bijective (f.baseChange (A ⧸ p))) : finrank A F = finrank A G := by
  have := (algebraMap A (A ⧸ p)).domain_nontrivial
  have eq := (LinearEquiv.ofBijective _ hf).finrank_eq
  rwa [finrank_baseChange, finrank_baseChange] at eq
end

section Local
variable [IsLocalRing A]
local notation "κ" => ResidueField A

/-- Nakayama for the map itself, when the coefficient ring is already local. -/
theorem surjective_of_residue [Module.Finite A B] (f : F →ₗ[A] B)
    (hf : Surjective (f.baseChange κ)) : Surjective f := by
  rw [← LinearMap.range_eq_top, ← IsLocalRing.map_tensorProduct_mk_eq_top]
  apply top_unique
  intro y _
  obtain ⟨z,rfl⟩ := hf y
  obtain ⟨x,rfl⟩ := TensorProduct.mk_surjective A F κ residue_surjective z
  exact ⟨f x, ⟨x,rfl⟩, (LinearMap.baseChange_tmul f (1 : κ) x).symm⟩

variable [Module.Finite A F] [Free A F] [Module.Finite A G] [Free A G]

/-- A perfect reduction of a pairing on finite free modules lifts to
a perfect pairing over the local ring. -/
theorem perfect_of_residue (b : F →ₗ[A] G →ₗ[A] A)
    (hb : (pairBaseChange κ b).IsPerfPair) : b.IsPerfPair := by
  have h := adjoint_baseChange κ b hb
  apply LinearMap.IsPerfPair.of_bijective
  exact OrzechProperty.bijective_of_surjective_of_finrank_le
    (M' := Dual A G) b (surjective_of_residue (B := Dual A G) b h.surjective)
    (finrank_eq_of_fiber (G := Dual A G) b (maximalIdeal A) h).le

/-- Perfection of the pulled-back pairing. No freeness of either
target is needed for this step. -/
theorem perfect_pullback (f : F →ₗ[A] B) (g : G →ₗ[A] C) (b : B →ₗ[A] C →ₗ[A] A)
    (hf : Bijective (f.baseChange κ)) (hg : Bijective (g.baseChange κ))
    (hb : (pairBaseChange κ b).IsPerfPair) : (b.compl₁₂ f g).IsPerfPair := by
  apply perfect_of_residue
  rw [pairBaseChange_pullback]
  exact LinearMap.IsPerfPair.compl₁₂ (pairBaseChange κ b)
    (.ofBijective _ hf) (.ofBijective _ hg)

/-- The multiplicity-space isomorphism in the local ring. -/
theorem bijective_of_residue [Module.Finite A B]
    (f : F →ₗ[A] B) (g : G →ₗ[A] C) (b : B →ₗ[A] C →ₗ[A] A)
    (hf : Bijective (f.baseChange κ)) (hg : Bijective (g.baseChange κ))
    (hb : (pairBaseChange κ b).IsPerfPair) : Bijective f := by
  have h := perfect_pullback f g b hf hg hb
  refine ⟨?_, surjective_of_residue f hf.surjective⟩
  intro x y eq
  apply (LinearMap.IsPerfPair.bijective_left (b.compl₁₂ f g)).injective
  ext z
  exact congrArg (fun v => b v (g z)) eq

/-- Both maps are isomorphisms and the pairing on the targets is perfect
over the local ring itself. -/
theorem bijective_and_perfect [Module.Finite A B] [Module.Finite A C]
    (f : F →ₗ[A] B) (g : G →ₗ[A] C) (b : B →ₗ[A] C →ₗ[A] A)
    (hf : Bijective (f.baseChange κ)) (hg : Bijective (g.baseChange κ))
    (hb : (pairBaseChange κ b).IsPerfPair) : Bijective f ∧ Bijective g ∧ b.IsPerfPair := by
  have h := perfect_pullback f g b hf hg hb
  have h₁ := bijective_of_residue f g b hf hg hb
  have h₂ : Bijective g := by
    refine ⟨?_, surjective_of_residue g hg.surjective⟩
    intro x y eq
    apply (LinearMap.IsPerfPair.bijective_right (b.compl₁₂ f g)).injective
    ext z
    exact congrArg (fun v => b (f z) v) eq
  exact ⟨h₁, h₂, LinearMap.IsPerfPair.congr (b.compl₁₂ f g)
    (LinearEquiv.ofBijective _ h₁).symm (LinearEquiv.ofBijective _ h₂).symm b rfl⟩

end Local

variable [Module.Finite A F] [Free A F] [Module.Finite A G] [Free A G]

/-- Invertibility on the residue fiber lifts to the localization between
finite free modules. -/
theorem localized_bijective_free (f : F →ₗ[A] G) (p : Ideal A) [p.IsMaximal]
    (hf : Bijective (f.baseChange (A ⧸ p))) :
    Bijective (LocalizedModule.map p.primeCompl f) := by
  let S := p.primeCompl
  let := Module.free_of_isLocalizedModule (Rₛ := Localization S) S
    (LocalizedModule.mkLinearMap S F)
  let := Module.free_of_isLocalizedModule (Rₛ := Localization S) S
    (LocalizedModule.mkLinearMap S G)
  apply OrzechProperty.bijective_of_surjective_of_finrank_le _
    (BraidCoinvariants.localized_surjective_of_fiber f p hf.surjective)
  rw [finrank_of_isLocalizedModule_of_free (Localization S) S (LocalizedModule.mkLinearMap S F),
    finrank_of_isLocalizedModule_of_free (Localization S) S (LocalizedModule.mkLinearMap S G),
    finrank_eq_of_fiber f p hf]

variable [Module.Finite A B]

/-- The map on the first color block is an isomorphism on the stalk.
The finite free hypothesis only concerns the two sources. -/
theorem localized_bijective (f : F →ₗ[A] B) (g : G →ₗ[A] C) (p : Ideal A) [p.IsMaximal]
    (b : B →ₗ[A] C →ₗ[A] A)
    (hf : Bijective (f.baseChange (A ⧸ p))) (hg : Bijective (g.baseChange (A ⧸ p)))
    (hb : (pairBaseChange (A ⧸ p) b).IsPerfPair) :
    Bijective (LocalizedModule.map p.primeCompl f) := by
  refine ⟨?_, BraidCoinvariants.localized_surjective_of_fiber f p hf.surjective⟩
  let h := b.compl₁₂ f g
  have he := localized_bijective_free (G := Dual A G) h p
    (pulled_adjoint_baseChange (A ⧸ p) f g b hf hg hb)
  let d : B →ₗ[A] Dual A G := b.compl₁₂ LinearMap.id g
  have eq (x : LocalizedModule p.primeCompl F) :
      LocalizedModule.map p.primeCompl h x =
        LocalizedModule.map p.primeCompl d (LocalizedModule.map p.primeCompl f x) := by
    induction x with | _ y s
    rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk]
    rfl
  intro x y hxy
  apply he.injective
  rw [eq, eq, hxy]

end CatLib.Frobenius.LocalPairing
