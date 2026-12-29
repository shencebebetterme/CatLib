/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:17:43 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticSector

/-! # The signed rational line in the quadratic case

With two conjugate pairs, a codegree-two line must vanish at its own
induction column. The paired twist bound is then an equality. The vacuum
probe forces the two signed dimension masses to sum to one half, leaving
no room for the complementary pair.

This is S. Palcoux, hexagon 2611.00986v3, Lemma 6.1, pp. 9–10.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory CharacterProjector IntrinsicSphericalization
open BalancedCover CentralInvolution SphericalCharacter Codegree Sector
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "K" => (signedGrothendieckRing C →+* ℂ)
local notation "D" => Cover C
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "e" => signedDimensionCharacter C
local notation "M" => inductionMass C
local notation "q" => quotientMap (signClass C + 1)
local notation "P" => coverPivotal C
local notation "A" => centralClass (P) (coverPivotal_spherical C)
local notation "o" => (Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ))

variable [Fintype (SimpleClass (Cover C))]

private theorem two_pairs [Fintype K] (card : Fintype.card K = 5)
    (χ ψ : K) (σ τ : G)
    (rational : ∀ ρ : G, ρ.toRingHom.comp χ = χ)
    (ep : σ.toRingHom.comp (e) ≠ (e)) (hp : τ.toRingHom.comp ψ ≠ ψ)
    (other : ∀ ρ : G, ρ.toRingHom.comp (e) ≠ ψ)
    {V : Type} [AddCommMonoid V] (x : K → V) :
    (∑ i, x i) = x χ + (x (e) + (x (σ.toRingHom.comp (e)) + (x ψ + x (τ.toRingHom.comp ψ)))) := by
  have a := (orbit_ne_fixed rational ep (AlgEquiv.refl : G)).symm
  have b := (orbit_ne_fixed rational ep σ).symm
  have c := (orbit_ne_fixed rational hp (AlgEquiv.refl : G)).symm
  have d' := (orbit_ne_fixed rational hp τ).symm
  have sep (ρ : G) : ρ.toRingHom.comp (e) ≠ τ.toRingHom.comp ψ := by
    intro eq
    apply other (ρ.trans τ.symm)
    apply RingHom.ext
    intro z
    change τ.symm (ρ ((e) z)) = ψ z
    rw [show ρ ((e) z) = τ (ψ z) from DFunLike.congr_fun eq z]
    exact τ.symm_apply_apply _
  change χ ≠ (e) at a
  change χ ≠ ψ at c
  have j : e ≠ ψ := other (AlgEquiv.refl : G)
  have k : e ≠ τ.toRingHom.comp ψ := sep (AlgEquiv.refl : G)
  have n1 : χ ∉ ({e,σ.toRingHom.comp (e), ψ,τ.toRingHom.comp ψ} : Finset K) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨a,b,c,d'⟩
  have n2 : e ∉ ({σ.toRingHom.comp (e), ψ,τ.toRingHom.comp ψ} : Finset K) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨ep.symm,j,k⟩
  have n3 : σ.toRingHom.comp (e) ∉ ({ψ,τ.toRingHom.comp ψ} : Finset K) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨other σ,sep σ⟩
  have n4 : ψ ∉ ({τ.toRingHom.comp ψ} : Finset K) :=
    fun h => hp.symm (Finset.mem_singleton.mp h)
  have all : Finset.univ = {χ,e,σ.toRingHom.comp (e),ψ,τ.toRingHom.comp ψ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,card,Finset.card_insert_of_notMem n1,Finset.card_insert_of_notMem n2,
      Finset.card_insert_of_notMem n3,Finset.card_insert_of_notMem n4,Finset.card_singleton]
  rw [all,Finset.sum_insert n1,Finset.sum_insert n2,Finset.sum_insert n3,
    Finset.sum_insert n4,Finset.sum_singleton]

private theorem signed_diagonal {g : ℕ} {a b : ℤ} (small : g < 3)
    (sum : a + (1 + (1 + (b + b))) = (g : ℤ))
    (sq : a^2 + (1 + (1 + (b^2 + b^2))) ≤ (g : ℤ)^2) :
    g = 2 ∧ a = 0 := by
  interval_cases g <;> norm_num at sum sq ⊢
  · nlinarith [sq_nonneg a,sq_nonneg b]
  · nlinarith [sq_nonneg a,sq_nonneg b]
  by_contra ne
  have bp := sq_pos_of_ne_zero (show b ≠ 0 by omega)
  have ap := sq_pos_of_ne_zero ne
  omega

/-- The rational row complementary to two nontrivial pairs of signed
characters cannot have codegree one or two. -/
theorem three_le_signed_two (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (deg : Module.finrank ℚ (dimensionField C) = 2)
    (ψ : K) (nonrat : ∃ τ : G, τ (signedQuotientCodegree C ψ) ≠ signedQuotientCodegree C ψ)
    (other : ∀ τ : G, τ.toRingHom.comp (e) ≠ ψ)
    (χ : K) (rational : ∀ σ : G, σ.toRingHom.comp χ = χ)
    (g : ℕ) (h : signedQuotientCodegree C χ = g) : 3 ≤ g := by
  by_contra! small
  let := Fintype.ofEquiv _ (signedRowEquiv rank)
  have card := signed_row_card rank
  have full := card.trans rank.symm
  obtain ⟨σ,move⟩ := moving irr
  obtain ⟨τ,t⟩ := nonrat
  have hp : τ.toRingHom.comp ψ ≠ ψ := by
    intro eq
    apply t
    rw [signedQuotientCodegree_conjugate,eq]
  have ep := signed_ne move
  let ρ := negativeRows C χ
  have fixed (γ : G) : γ.toRingHom.comp ρ = ρ :=
    congrArg (fun a : K => a.comp q) (rational γ)
  have hf : dualCodegree ρ = 2 * g := by
    change dualCodegree (χ.comp q) = _
    rw [signedQuotientCodegree_pullback,h]
  obtain ⟨x,entry,sum,squares,unit,constant⟩ := signed_orbit_bound C full ρ fixed hf
  rw [two_pairs card χ ψ σ τ rational ep hp other x,constant,constant,unit] at sum
  rw [two_pairs card χ ψ σ τ rational ep hp other (fun i => x i ^ 2),
    constant,constant,unit,one_pow] at squares
  obtain ⟨rfl,diag⟩ := signed_diagonal small sum squares
  obtain ⟨m,a,mp,aa,pair,bound,sat⟩ := perron_orbit_bound C ρ fixed hf
  have az : a = 0 := by
    have ac : (a : ℂ) = x χ := aa.symm.trans (entry χ)
    exact (Int.cast_injective ac).trans diag
  subst a
  have orbit := (card_perron_rows rank irr).trans deg
  rw [orbit] at bound sat
  norm_num at bound sat
  have me : m = 1 := by rw [abs_of_pos mp] at bound; omega
  subst m
  have ne : ρ ≠ pivotalCharacter (P) := by
    rw [← signedDimensionCharacter_pullback C]
    apply (signed_pullback_injective C).ne
    exact (orbit_ne_fixed rational ep (AlgEquiv.refl : G)).symm
  have weight := sat (by norm_num) (negative_sign C χ) ne
  rw [pair_sum orbit move] at weight
  have wp : 2 * (M (e) + M (σ.toRingHom.comp (e))) = 1 := by
    norm_num at weight
    exact_mod_cast weight
  have pm := pair (d) (self_mem_rowOrbit _)
  rw [ordinaryRows_perron] at pm
  have point : 2 * M χ = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_one,inductionMass_eq,h]
    change 2 * (ρ (GrothendieckRing.of (A (o)).rep.1) / (↑(2 : ℕ) : ℂ)) = _
    rw [pm]
    norm_num
  have total := inductionMass_sum C full
  rw [two_pairs card χ ψ σ τ rational ep hp other (M)] at total
  linarith only [wp,point,total,inductionMass_pos C ψ,inductionMass_pos C (τ.toRingHom.comp ψ)]

end CatLib.RankFive
