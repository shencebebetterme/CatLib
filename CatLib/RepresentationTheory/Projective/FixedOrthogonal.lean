/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:58:30 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.FixedNorm

/-! # Orthogonal splitting into fixed and moved sections

In a fully ramified abelian section K/A, the fixed section for a
coprime action is nondegenerate. Its orthogonal complement has no
nontrivial fixed coset. Both factors are invariant under the normalizer
of the acting subgroup. They need not be invariant under all of G.
-/

public section
namespace CatLib.ProjectiveRep.InvariantWeight
open Subgroup
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K Z B C : Subgroup E} {χ : E → kˣ}

/-- In an orthogonal product, full ramification of the product implies
full ramification of the second factor. -/
theorem full_orthogonal_factor (w : InvariantWeight G A χ) (kg : K ≤ G)
    (ab : ⁅K,K⁆ ≤ A) (full : NoRegularCosets K A χ)
    (base : A ≤ B) (join : B ⊔ C = K)
    (orth : ∀ c ∈ C, ∀ b ∈ B, χ ⁅c,b⁆ = 1) : NoRegularCosets C A χ := by
  have bk : B ≤ K := le_sup_left.trans join.le
  have ck : C ≤ K := le_sup_right.trans join.le
  have cc := (commutator_mono ck ck).trans ab
  have norm : C ≤ normalizer (B : Set E) :=
    le_normalizer_iff_commutator_le_right.mpr ((commutator_mono ck bk).trans (ab.trans base))
  intro x hx reg
  have xr := (w.mem_radical_iff (ck.trans kg) cc).mpr ⟨hx, reg⟩
  have xc := ((w.mem_orthogonal (ck.trans kg) (ck.trans kg) cc).mp xr).2
  apply full x (ck hx)
  apply ((w.mem_radical_iff kg ab).mp _).2
  apply (w.mem_orthogonal kg kg ab).mpr
  refine ⟨ck hx, fun y hy => ?_⟩
  change y ∈ (K : Set E) at hy
  rw [← join, coe_mul_of_right_le_normalizer_left B C norm] at hy
  obtain ⟨b, hb, c, hc, rfl⟩ := hy
  have mul : χ ⁅x,b*c⁆ = χ ⁅x,b⁆ * χ ⁅x,c⁆ :=
    map_mul (w.weightPairing kg kg ab ⟨x, ck hx⟩) (⟨b, bk hb⟩ : K) (⟨c, ck hc⟩ : K)
  rw [mul, orth x hx b hb, xc c hc, one_mul]

/-- Orthogonal decomposition for a coprime action on a fully ramified
abelian section. B/A is the fixed section and C/A has trivial fixed points. -/
theorem exists_fixed_orthogonal (w : InvariantWeight G A χ) [Finite E]
    {p n : ℕ} [Fact p.Prime] (ak : A ≤ K) (kg : K ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A) (full : NoRegularCosets K A χ)
    (az : A ≤ Z) (zg : Z ≤ G) (inter : K ⊓ Z = A)
    (pp : A.relIndex Z = p ^ n) (cop : ¬ p ∣ A.relIndex K) :
    ∃ B C : Subgroup E, B ≤ K ∧ C ≤ K ∧ B ⊓ C = A ∧ B ⊔ C = K ∧
      (∀ c ∈ C, ∀ b ∈ B, χ ⁅c,b⁆ = 1) ∧
      NoRegularCosets B A χ ∧ NoRegularCosets C A χ ∧
      B = K ⊓ normalizer (Z : Set E) ∧ C ⊓ (G ⊓ normalizer (Z : Set E)) = A ∧
      G ⊓ normalizer (Z : Set E) ≤ normalizer (B : Set E) ∧
      G ⊓ normalizer (Z : Set E) ≤ normalizer (C : Set E) := by
  let H := G ⊓ normalizer (Z : Set E)
  let B := K ⊓ normalizer (Z : Set E)
  have bk : B ≤ K := inf_le_left
  have base : A ≤ B := le_inf ak (az.trans le_normalizer)
  have cent := (commutator_mono_right bk).trans ab
  have fb : NoRegularCosets B A χ := w.full_on_fixed ak kg nk ab full az zg inter pp cop
  have nb : H ≤ normalizer (B : Set E) :=
    (le_inf (inf_le_left.trans nk) (inf_le_right.trans le_normalizer)).trans
      inf_normalizer_le_normalizer_inf
  -- Work over KH, where B is normal because K/A is abelian.
  have big : K ⊔ H ≤ G := sup_le kg inf_le_left
  have norm : K ⊔ H ≤ normalizer (B : Set E) :=
    sup_le (le_normalizer_iff_commutator_le_right.mpr (cent.trans base)) nb
  have small := w.restrict (ak.trans (show K ≤ K ⊔ H from le_sup_left)) big
  obtain ⟨C, ck, nc, meet, join, orth⟩ := small.exists_orthogonal base bk le_sup_left
    norm (big.trans nk) cent fb
  have fc := w.full_orthogonal_factor kg ab full base join orth
  refine ⟨B, C, bk, ck, meet, join, orth, fb, fc, rfl, ?_, nb, le_sup_right.trans nc⟩
  have ac := meet.ge.trans inf_le_right
  apply le_antisymm
  · exact (le_inf (le_inf (inf_le_left.trans ck) (inf_le_right.trans inf_le_right))
      inf_le_left).trans meet.le
  · exact le_inf ac (le_inf w.le (az.trans le_normalizer))

end CatLib.ProjectiveRep.InvariantWeight
