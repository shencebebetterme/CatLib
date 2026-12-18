/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:36:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitEdgeTrace
public import CatLib.FusionCategory.Frobenius.OrbitIdealGolden
public import CatLib.FusionCategory.Frobenius.OrbitGlobalPlace

/-! # Relative splitting over the Fibonacci dimension field -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue DeligneExchange
open scoped NumberField IntermediateField
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}

def SplitOver (E : IntermediateField ℚ ℂ) (z : ℂ) (l : ℕ) : Prop :=
  ∃ P Q : Ideal (𝓞 E), P.IsPrime ∧ Q.IsPrime ∧ (l : 𝓞 E) ∈ P ∧ (l : 𝓞 E) ∈ Q ∧
    P ≠ Q ∧ ∀ r : 𝓞 E, emb E r ∈ ℚ⟮z⟯ → (r ∈ P ↔ r ∈ Q)

theorem split_of_move {E : IntermediateField ℚ ℂ} {P : Ideal (Zbar)}
    (pm : P.IsMaximal) (mem : (l : Zbar) ∈ P) {σ : A} {z : ℂ} (fixed : σ z = z)
    (move : contraction P E ≠ P.comap (conjugateEmbedding E σ)) : SplitOver E z l := by
  refine ⟨_,_,Ideal.comap_isPrime (algebraicEmbedding E) P,
    Ideal.comap_isPrime (conjugateEmbedding E σ) P,?_,?_,move,?_⟩
  · change algebraicEmbedding E (l : 𝓞 E) ∈ P
    rwa [map_natCast]
  · change conjugateEmbedding E σ (l : 𝓞 E) ∈ P
    rwa [map_natCast]
  intro r hr
  have same : σ.toAlgHom.comp (ℚ⟮z⟯).val = (ℚ⟮z⟯).val := by
    apply adjoin_algHom_ext ℚ
    rintro _ ⟨⟩
    exact fixed
  have eq : conjugateEmbedding E σ r = algebraicEmbedding E r :=
    Subtype.ext (DFunLike.congr_fun same (⟨_,hr⟩ : ℚ⟮z⟯))
  change _ ∈ P ↔ conjugateEmbedding E σ r ∈ P
  rw [eq]

theorem signed_edge (loop : FibonacciLoop a) (x : I) (pr : l.Prime) :
    ¬ (l : ℤ) ∣ M a (loop.mate x) x := by
  have edge : (fusionMultiplicity ℂ a.rep (loop.mate x).rep x.rep : ℤ) = 1 := by
    simpa only [loop.involutive x] using
      (show (fusionMultiplicity ℂ a.rep (loop.mate x).rep (loop.mate (loop.mate x)).rep : ℤ) = 1
        from loop.edge (loop.mate x))
  obtain ⟨le,par⟩ := signedCoefficient_bounds C a (loop.mate x) x
  rw [edge,abs_le] at le
  rw [edge,Int.modEq_iff_dvd] at par
  have e : M a (loop.mate x) x = 1 ∨ M a (loop.mate x) x = -1 := by omega
  rcases e with eq|eq <;> simpa [eq] using (Nat.prime_iff_prime_int.mp pr).not_dvd_one

theorem golden_conjugates (p : PivotalStructure C) (hs : p.IsSpherical)
    (loop : FibonacciLoop a) : ∃ w : ℂ, IsIntegral ℤ w ∧
      ∀ σ : A, σ (d a) = d a ∨ σ (d a) = w := by
  let z := pivotalDimension ℂ p a.rep
  have iz : IsIntegral ℤ (1-z) := isIntegral_one.sub (pivotalDimension_isIntegral ℂ p a.rep)
  have two (σ : A) : σ z = z ∨ σ z = 1-z := by
    have poly : z ^ 2 = 1 + z := fib_equation p loop
    have other := congrArg σ poly
    rw [map_pow,map_add,map_one] at other
    have eq : (σ z - z) * (σ z + z - 1) = 0 := by linear_combination other - poly
    rcases mul_eq_zero.mp eq with e|e
    · exact Or.inl (sub_eq_zero.mp e)
    exact Or.inr (by linear_combination e)
  have eq : z ^ 2 = d a ^ 2 := pivotal_square p hs a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · exact ⟨1-z,iz,fun σ => by rw [← e]; exact two σ⟩
  · refine ⟨-(1-z),iz.neg,fun σ => ?_⟩
    rw [show d a = -z by rw [e,neg_neg],map_neg]
    simpa only [neg_inj] using two σ

theorem golden_split (p : PivotalStructure C) (hs : p.IsSpherical)
    (loop : FibonacciLoop a) (test : ScalarTest s V l b) (pr : l.Prime)
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x)) (out : x ∉ V) :
    SplitOver (K n) (d a) l := by
  obtain ⟨P,pm,mem,force⟩ := common_prime test pr
  obtain ⟨w,iw,two⟩ := golden_conjugates p hs loop
  have hx : x ∈ piece C n x := (piece_eq_iff ..).mp rfl
  obtain ⟨σ,fixed,move⟩ := edge_separation test pr pm mem force full out (loop.stage n)
    (loop.piece_mem hx) (loop.ne x) (signed_edge loop x pr) iw two
  exact split_of_move pm mem fixed move

def RelativeTest (V : Set I) (l : ℕ) : Prop :=
  ∀ n x, x ∉ V → (O (n+1) x).card ≤ finrank ℚ (orbitSpan (n+1) x) →
    ∀ a : I, FibonacciLoop a → SplitOver ℚ⟮(F)⟯ (d a) l

theorem relative_test (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (pr : l.Prime) : RelativeTest V l := by
  intro n x out full a loop
  rw [← field_eq_global p hs n]
  exact golden_split p hs loop test pr full out

theorem of_no_golden_split (p : PivotalStructure C) (hs : p.IsSpherical)
    (loop : FibonacciLoop a) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x))
    (exclude : ∀ l : ℕ, l.Prime → l ^ 2 ∣ blockSize n x → ¬ SplitOver (K n) (d a) l) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,b,sub,out,pr,test⟩ := intrinsic_scalar s fail
  obtain ⟨P,pm,mem,block⟩ := block_test test pr
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  have dv := pow_dvd_pow_of_dvd (prime_norm pm pr mem (K n)) 2
  rw [← map_pow] at dv
  exact exclude l pr
    (dv.trans (Ideal.absNorm_dvd_absNorm_of_le ((block_subset sub n).trans (block.square n))))
    (golden_split p hs loop test pr full out)

end CatLib.Frobenius.Tower.OrbitDegree
