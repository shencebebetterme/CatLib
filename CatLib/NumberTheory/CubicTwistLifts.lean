/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:03:10 +08:00
-/
module

public import CatLib.NumberTheory.CubicTwistPrimes
public import CatLib.NumberTheory.CubicCyclotomic
public import CatLib.Classification.RankThree.Codegrees.CodegreeGalois
public import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Cubic lifts fixing every indicator in a prime-residue average -/
@[expose] public section
noncomputable section
namespace CatLib
open IntermediateField Polynomial
open scoped IntermediateField

/-- If the cyclotomic degree is coprime to three, all three cubic embeddings
have complex extensions fixing the cyclotomic field. -/
theorem cubic_lifts_fixing_cyclotomic (L : IntermediateField ℚ ℂ) (degree : Module.finrank ℚ L=3)
    (M : ℕ) (pos : 0<M) (cop : Nat.Coprime 3 M.totient) :
    ∃ (σ : Fin 3 ≃ (L →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)),
      (∀ i (x : L), τ i x=σ i x) ∧ ∀ i (x : indicatorValueField ℂ M),τ i x=x := by
  classical
  let A := algebraicClosure ℚ ℂ
  let : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by omega)
  have sub : L≤A := fun x hx =>
    mem_algebraicClosure_iff'.mpr ((Algebra.IsIntegral.isIntegral (R:=ℚ) (⟨x,hx⟩:L)).map L.val)
  let B := IntermediateField.restrict sub
  have dim : Module.finrank ℚ B=3 := (restrictAlgEquiv sub).toLinearEquiv.finrank_eq.symm.trans degree
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  let : NeZero M := ⟨pos.ne'⟩
  obtain ⟨z,root⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A M
  let J := ℚ⟮z⟯
  have zint : IsIntegral ℚ z := ⟨X^M-C (1:ℚ),monic_X_pow_sub_C 1 pos.ne',by simp [root.pow_eq_one]⟩
  have degJ : Module.finrank ℚ J=M.totient := by
    rw [adjoin.finrank zint,←root.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat pos),
      natDegree_cyclotomic]
  let : FiniteDimensional ℚ B := FiniteDimensional.of_finrank_pos (by omega)
  let := Fintype.ofFinite (B →ₐ[ℚ] A)
  have card : Fintype.card (B →ₐ[ℚ] A)=3 := by
    rw [Fintype.card_eq_nat_card,← Field.finSepDegree_eq_of_isAlgClosed,
      Field.finSepDegree_eq_finrank_of_isSeparable,dim]
  let σ := (Fintype.equivFinOfCardEq card).symm
  choose γ lifts fixed using fun i => RankThree.exists_automorphism_of_linearDisjoint B J
    (.of_finrank_coprime (by rwa [dim,degJ])) (σ i) J.val
  choose f hf using fun i => RankThree.extend_algebraicNumbers_aut (γ i).toRingEquiv
  let ρ (i : Fin 3) := (f i).toRatAlgEquiv.toAlgHom.comp L.val
  have inj : Function.Injective ρ := by
    intro i j he
    apply σ.injective (AlgHom.ext fun x => Subtype.ext ?_)
    let y : L := ⟨x.val.val,(mem_restrict sub x.val).mp x.property⟩
    have eq : f i y=f j y := DFunLike.congr_fun he y
    rw [←lifts i x,←lifts j x]
    exact (hf i x.val).symm.trans (eq.trans (hf j x.val))
  have cx : Fintype.card (Fin 3)=Fintype.card (L →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin,Fintype.card_eq_nat_card,←Field.finSepDegree_eq_of_isAlgClosed,
      Field.finSepDegree_eq_finrank_of_isSeparable,degree]
  refine ⟨Equiv.ofBijective ρ ((Fintype.bijective_iff_injective_and_card ρ).mpr ⟨inj,cx⟩),
    fun i => (f i).toRatAlgEquiv,fun _ _ => rfl,fun i x => ?_⟩
  let K := indicatorValueField ℂ M
  have all : (f i).toRatAlgEquiv.toAlgHom.comp K.val=K.val := by
    apply adjoin_algHom_ext ℚ
    intro y hy
    have int : IsIntegral ℚ y := ⟨X^M-C (1:ℚ),monic_X_pow_sub_C 1 pos.ne',by simp [show y^M=1 from hy]⟩
    let w : A := ⟨y,mem_algebraicClosure_iff'.mpr int⟩
    have hw : w^M=1 := Subtype.ext hy
    obtain ⟨j,_,hj⟩ := root.eq_pow_of_pow_eq_one hw
    have mem : w∈J := by
      rw [←hj]
      exact J.toSubalgebra.pow_mem (mem_adjoin_simple_self ℚ z) j
    exact (hf i w).trans (congrArg Subtype.val (fixed i ⟨w,mem⟩))
  exact DFunLike.congr_fun all x

/-- A single family of lifts fixes the fields of all six even indicators
at all chosen prime powers, while the primes represent every twist unit
up to sign. -/
theorem cubic_twist_averaging_lifts (L : IntermediateField ℚ ℂ) (degree : Module.finrank ℚ L=3)
    {N : ℕ} [NeZero N] (dvd : 3∣N) :
    ∃ (p : (ZMod N)ˣ → ℕ) (σ : Fin 3 ≃ (L →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)),
      (∀ u,((p u:ℕ):ZMod N)=u ∨ ((p u:ℕ):ZMod N)= -u) ∧
      (∀ i (x : L),τ i x=σ i x) ∧ ∀ i r,1≤r → r≤6 → ∀ u (x : indicatorValueField ℂ (2*r*p u)),τ i x=x := by
  obtain ⟨p,M,pos,cop,same,dv⟩ := cubic_twist_prime_orders dvd
  obtain ⟨σ,τ,lifts,fix⟩ := cubic_lifts_fixing_cyclotomic L degree M pos cop
  exact ⟨p,σ,τ,same,lifts,fun i r low high u x => fix i ⟨x,indicatorValueField_le_of_dvd (dv r low high u) x.2⟩⟩

end CatLib
