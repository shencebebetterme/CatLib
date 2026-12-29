/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:55:00 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.CharacterRing
public import CatLib.CategoryTheory.Monoidal.GrothendieckBiproduct

/-! # Highest-weight decompositions in the category and in its Grothendieck ring -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.FiniteTypeOne

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open GrothendieckRing Hopf
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {k I : Type u} [Field k] {D : Datum k I} (hq : ¬ IsOfFinOrder D.q)

/-- An intertwining identification with a finite product of vector spaces
exhibits a categorical biproduct of the corresponding representations. -/
theorem nonempty_iso_biproduct {n : ℕ} (X : FiniteTypeOne D) (Y : Fin n → FiniteTypeOne D)
    (f : X.obj.V ≃ₗ[k] ((j : Fin n) → (Y j).obj.V))
    (hf : ∀ a x j, f (X.obj.ρ a x) j = (Y j).obj.ρ a (f x j)) :
    letI := abelian D hq
    Nonempty (X ≅ ⨁ Y) := by
  let := abelian D hq
  let F := (ordinaryTypeOne D).ι ⋙ FiniteModuleRep.forget k (U D)
  let p (j : Fin n) : X ⟶ Y j := (ordinaryTypeOne D).homMk
    ⟨ModuleCat.ofHom ((LinearMap.proj j).comp f.toLinearMap), fun a x => hf a x j⟩
  let g := biproduct.lift p
  let E := F.mapBiproduct Y ≪≫ ModuleCat.biproductIsoPi (F.obj ∘ Y)
  have he : F.map g ≫ E.hom = f.toModuleIso.hom := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => funext fun j => ?_
    have hj : (F.map g ≫ E.hom) ≫
        ModuleCat.ofHom (LinearMap.proj j : (∀ i, (F.obj ∘ Y) i) →ₗ[k] (F.obj ∘ Y) j) =
        F.map (p j) := by
      erw [← ModuleCat.biproductIsoPi_inv_comp_π, Category.assoc, Iso.trans_hom,
        Category.assoc, Iso.hom_inv_id_assoc, Functor.mapBiproduct_hom, biproduct.lift_π,
        ← F.map_comp, biproduct.lift_π]
    exact congrArg (fun t => ModuleCat.Hom.hom t x) hj
  have : IsIso (F.map g ≫ E.hom) := he.symm ▸ inferInstanceAs (IsIso f.toModuleIso.hom)
  have := IsIso.of_isIso_comp_right (F.map g) E.hom
  have := isIso_of_reflects_iso g F
  exact ⟨asIso g⟩

variable [Fintype I] (hD : D.IsFiniteType)

/-- The type-one object associated to a dominant integral weight. -/
def highestObject (x : {m : I → ℤ // 0 ≤ m}) : FiniteTypeOne D :=
  ⟨{ V := ModuleCat.of k (highestSimple D x.val)
     finite := highestSimple_finite hD hq x.property
     ρ := Algebra.lsmul k k (highestSimple D x.val) },
    typeOne_highestSimple D x.val⟩

@[simp] theorem formalCharacter_highestObject (x : {m : I → ℤ // 0 ≤ m}) :
    formalCharacter hq (highestObject hq hD x) = D.weylCharacter x.val := by
  apply weightEmbedding_injective D
  rw [weightEmbedding_formalCharacter]
  exact rootCharacter_highestSimple hD hq x.property

variable [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
include h₂

/-- Every ordinary type-one object is a finite biproduct of highest-weight objects. -/
theorem exists_decomposition (X : FiniteTypeOne D) :
    letI := abelian D hq
    ∃ (n : ℕ) (z : Fin n → {x : I → ℤ // 0 ≤ x}),
      Nonempty (X ≅ ⨁ fun i => highestObject hq hD (z i)) := by
  obtain ⟨n, z, hz, ⟨f, hf⟩, _⟩ := exists_pi_highestSimple (ρ := X.obj.ρ) h₂ hD hq X.property
  refine ⟨n, fun i => ⟨z i, hz i⟩, nonempty_iso_biproduct hq X _ f ?_⟩
  exact fun a x j => congrFun (LinearMap.congr_fun (hf a) x) j

/-- In the Grothendieck ring a genuine object is a sum of highest-weight classes. -/
theorem exists_sum_highest (X : FiniteTypeOne D) :
    ∃ (n : ℕ) (z : Fin n → {x : I → ℤ // 0 ≤ x}),
      of X = ∑ j, of (highestObject hq hD (z j)) := by
  let := abelian D hq
  obtain ⟨n, z, ⟨e⟩⟩ := exists_decomposition hq hD h₂ X
  exact ⟨n, z, (of_iso e).trans (of_biproduct _)⟩

/-- Multiplication of highest-weight classes and multiplication of Weyl
characters have the same nonnegative integral coefficients. -/
theorem product_highest (x y : {x : I → ℤ // 0 ≤ x}) :
    ∃ (n : ℕ) (z : Fin n → {x : I → ℤ // 0 ≤ x}),
      of (highestObject hq hD x) * of (highestObject hq hD y) =
        ∑ j, of (highestObject hq hD (z j)) ∧
      D.weylCharacter x.val * D.weylCharacter y.val = ∑ j, D.weylCharacter (z j).val := by
  obtain ⟨n, z, e⟩ := exists_sum_highest hq hD h₂
    (highestObject hq hD x ⊗ highestObject hq hD y)
  rw [of_tensor] at e
  refine ⟨n, z, e, ?_⟩
  simpa only [map_mul, map_sum, characterRingHom_of, formalCharacter_highestObject]
    using congrArg (characterRingHom hq) e

end CatLib.QuantumGroup.FiniteTypeOne
