/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:00:29 +08:00
-/
module

public import CatLib.NumberTheory.FixedField
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Fixed fields and conjugation in a finite abelian subfield of ℂ -/

@[expose] public section
noncomputable section
namespace CatLib
open IntermediateField
set_option backward.isDefEq.respectTransparency false
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]

theorem mem_of_stabilizer {z : ℂ} (hz : IsIntegral ℚ z)
    (h : ∀ σ : G, (∀ x ∈ K, σ x = x) → σ z = z) : z ∈ K := by
  have sub : K ≤ algebraicClosure ℚ ℂ := fun x hx =>
    mem_algebraicClosure_iff'.mpr ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x,hx⟩ : K)).map K.val)
  exact mem_of_fixed_complex K sub (mem_algebraicClosure_iff'.mpr hz)
    (fun σ => h σ.toRatAlgEquiv)


omit [FiniteDimensional ℚ K] in
theorem aut_mem_of_normal [Normal ℚ K] {z : ℂ} (hz : z ∈ K) (σ : G) : σ z ∈ K := by
  rw [← show (σ.restrictNormal K ⟨z,hz⟩ : ℂ) = σ z from
    AlgEquiv.restrictNormal_commutes σ K ⟨z,hz⟩]
  exact Subtype.property _

omit [FiniteDimensional ℚ K] in
theorem aut_comm_of_abelian [IsAbelianGalois ℚ K] {z : ℂ} (hz : z ∈ K) (σ τ : G) :
    σ (τ z) = τ (σ z) := by
  let a : K := ⟨z,hz⟩
  have h := congrArg (fun f : K ≃ₐ[ℚ] K => ((f a : K) : ℂ))
    (mul_comm' (σ.restrictNormal K) (τ.restrictNormal K))
  have lift (u : G) (y : K) : (u.restrictNormal K y : ℂ) = u y :=
    AlgEquiv.restrictNormal_commutes u K y
  simpa only [AlgEquiv.mul_apply,lift] using h


theorem aut_pow_finrank [IsGalois ℚ K] {z : ℂ} (hz : z ∈ K) (σ : G) :
    (σ ^ Module.finrank ℚ K) z = z := by
  let r := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℂ) K
  have h : r (σ ^ Module.finrank ℚ K) = 1 := by
    rw [map_pow,← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  let a : K := ⟨z,hz⟩
  have lift (u : G) : (r u a : ℂ) = u z := AlgEquiv.restrictNormal_commutes u K a
  rw [← lift,h]
  rfl


omit [FiniteDimensional ℚ K] in
theorem aut_eq_of_generator {z : ℂ} (gen : K = adjoin ℚ {z}) {σ τ : G}
    (eq : σ z = τ z) : ∀ y ∈ K, σ y = τ y := by
  have same : σ.toAlgHom.comp K.val = τ.toAlgHom.comp K.val := by
    subst K
    apply adjoin_algHom_ext ℚ
    rintro _ (rfl : _ = z)
    exact eq
  exact fun y hy => DFunLike.congr_fun same ⟨y,hy⟩

/-- An action with the same stabilizer as a primitive element has a full orbit. -/
theorem card_complex_orbit [IsGalois ℚ K] {ι : Type*} {z : ℂ} (gen : K = adjoin ℚ {z})
    (u : G → ι) (same : ∀ σ τ, u σ = u τ ↔ σ z = τ z) :
    Nat.card (Set.range u) = Module.finrank ℚ K := by
  let r := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℂ) K
  have lift (σ : G) (a : K) : (r σ a : ℂ) = σ a := AlgEquiv.restrictNormal_commutes σ K a
  have zK : z ∈ K := by rw [gen]; exact mem_adjoin_simple_self ℚ z
  let t (i : Set.range u) := i.property.choose
  have ht (i : Set.range u) : u (t i) = i.val := i.property.choose_spec
  let v := r ∘ t

  have bij : Function.Bijective v := by
    constructor
    · intro i j eq
      have a : t i z = t j z := (lift (t i) ⟨z,zK⟩).symm.trans
        ((congrArg (fun e : K ≃ₐ[ℚ] K => (e ⟨z,zK⟩ : ℂ)) eq).trans (lift (t j) ⟨z,zK⟩))
      exact Subtype.ext ((ht i).symm.trans (((same _ _).mpr a).trans (ht j)))
    · intro f
      obtain ⟨σ,h⟩ := extend_complex_embedding K (K.val.comp f.toAlgHom)
      let i : Set.range u := ⟨u σ,σ,rfl⟩
      have a := (same (t i) σ).mp (ht i)
      refine ⟨i,AlgEquiv.ext fun y => Subtype.ext ?_⟩
      exact (lift (t i) y).trans ((aut_eq_of_generator K gen a _ y.property).trans (h y))
  exact (Nat.card_congr (Equiv.ofBijective _ bij)).trans (IsGalois.card_aut_eq_finrank ℚ K)

end CatLib
