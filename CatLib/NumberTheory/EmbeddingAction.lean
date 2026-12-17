/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:07:51 +08:00
-/
module

public import CatLib.NumberTheory.DimensionEmbeddings
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.GroupAction.Hom

/-! # The action of complex automorphisms on the embeddings of a normal field -/

@[expose] public section
noncomputable section
namespace CatLib
open IntermediateField

/-- A numbering of the distinct conjugates in a finite abelian Galois
extension gives a transitive action with commuting permutations. The action
simultaneously permutes the images of every element of the field. -/
theorem embedding_permutation_action {n : ℕ} (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] [IsGalois ℚ K] [IsMulCommutative (K ≃ₐ[ℚ] K)]
    (degree : Module.finrank ℚ K = n) (x : K) (τ : Fin n → (ℂ ≃ₐ[ℚ] ℂ))
    (distinct : Function.Injective (fun i => τ i x)) :
    ∃ ρ : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (Fin n),
      (∀ σ i (y : K), τ (ρ σ i) (y : ℂ) = σ (τ i y)) ∧
      (∀ i j, ∃ σ, ρ σ i = j) ∧ ∀ σ γ, Commute (ρ σ) (ρ γ) := by
  classical
  let G := K ≃ₐ[ℚ] K
  let r := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℂ) K
  let f (i : Fin n) : G := r (τ i)
  have lift (σ : ℂ ≃ₐ[ℚ] ℂ) (y : K) : (r σ y : ℂ) = σ y := AlgEquiv.restrictNormal_commutes σ K y
  have inj : Function.Injective f := by
    intro i j eq
    apply distinct
    exact (lift (τ i) x).symm.trans ((congrArg (fun h : G => (h x : ℂ)) eq).trans (lift (τ j) x))
  let := Fintype.ofFinite G
  have card : Fintype.card (Fin n) = Fintype.card G := by
    rw [Fintype.card_fin,Fintype.card_eq_nat_card,← degree,IsGalois.card_aut_eq_finrank]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩)
  let act := e.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)
  let ρ := act.comp r
  have index (σ : ℂ ≃ₐ[ℚ] ℂ) (i : Fin n) : e (ρ σ i) = r σ * e i := by
    change e (e.symm (r σ * e i)) = _
    exact e.apply_symm_apply _
  have eq (σ : ℂ ≃ₐ[ℚ] ℂ) (i : Fin n) (y : K) : τ (ρ σ i) (y : ℂ) = σ (τ i y) := by
    calc
      _ = (e (ρ σ i) y : ℂ) := (lift _ _).symm
      _ = ((r σ) ((e i) y) : ℂ) := congrArg (fun g : G => (g y : ℂ)) (index σ i)
      _ = _ := (lift σ _).trans (congrArg σ (lift (τ i) y))
  refine ⟨ρ,eq,fun i j => ⟨(τ i).symm.trans (τ j),distinct (by simpa using eq ((τ i).symm.trans (τ j)) i x)⟩,?_⟩
  intro σ γ
  exact (show Commute (r σ) (r γ) from mul_comm' _ _).map act

end CatLib
