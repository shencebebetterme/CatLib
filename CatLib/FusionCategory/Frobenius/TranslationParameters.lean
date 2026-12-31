/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:29:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PivotReduction

/-! # Polynomial coordinates separating translation and differences -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Mixed IsLocalRing

/-- Put the sum in slot i and the differences from i in all other slots. -/
def separated (i : Fin n) (z : Fin n → R) (j : Fin n) :=
  if j = i then ∑ b, z b else z j - z i

def offset (i : Fin n) (v : Fin n → R) (j : Fin n) :=
  if j = i then 0 else v j

theorem offset_sep (i j : Fin n) (z : Fin n → R) :
    offset i (separated i z) j = z j - z i := by
  by_cases e : j = i <;> simp [offset,separated,e]

theorem separated_map (e : R →+* S) (i : Fin n) (z : Fin n → R) :
    e ∘ separated i z = separated i (e ∘ z) := by
  funext j
  by_cases h : j = i <;> simp [h,separated]

theorem separated_mem (D : Subring R) (i : Fin n) {z : Fin n → R} (m : ∀ j, z j ∈ D) (j) :
    separated i z j ∈ D := by
  unfold separated
  split
  · exact D.sum_mem fun a _ => m a
  exact D.sub_mem (m _) (m _)

theorem separated_field (i : Fin n) (x : Fin n → K) (hn : (n : k) ≠ 0) :
    fixedField k (separated i x) = fixedField k x := by
  let F := fixedField k x
  let L := fixedField k (separated i x)
  have t (j) : separated i x j ∈ L := IntermediateField.subset_adjoin _ _ (mem_range_self _)
  have d (j) : x j - x i ∈ L := by
    by_cases e : j = i
    · rw [e,sub_self]; exact L.zero_mem
    simpa [separated,e] using t j
  have u : (∑ j, x j) ∈ L := by simpa [separated] using t i
  have nz : (n : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]; exact (map_ne_zero_iff _ (algebraMap k K).injective).mpr hn
  have v : x i ∈ L := by
    have a := L.sum_mem (t := Finset.univ) (fun j _ => d j)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
    have m := L.div_mem (L.sub_mem u a) (L.natCast_mem n)
    rwa [sub_sub_cancel,mul_div_cancel_left₀ _ nz] at m
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr <;> rintro _ ⟨j,rfl⟩
  · exact separated_mem F.toSubring i (fun j =>
      IntermediateField.subset_adjoin _ _ (mem_range_self j)) _
  change x j ∈ L
  simpa only [sub_add_cancel] using L.add_mem (d j) v

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem separated_independent (i : Fin n) (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0) :
    AlgebraicIndependent k (separated i x) := by
  let F := fixedField k x
  let v (j) : F := ⟨_,IntermediateField.subset_adjoin k _ (mem_range_self j)⟩
  have a : AlgebraicIndependent k v := AlgebraicIndependent.of_comp F.val h
  have : Algebra.IsAlgebraic (fixedField k (separated i v)) F := by
    rw [separated_field i v hn]
    exact adjoin_generators (k := k) (a := x)
  have := Algebra.IsAlgebraic.trans (Algebra.adjoin k (range (separated i v)))
    (IntermediateField.adjoin k (range (separated i v))) F
  have t : AlgebraicIndependent k (separated i v) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite _ _ a.cardinalMk_le_trdeg).1
  have e : F.val ∘ separated i v = separated i x := separated_map F.val.toRingHom i v
  rw [← e]
  exact t.map' (f := F.val) F.val.injective

theorem separated_gauss (i : Fin n) {V : ValuationSubring k} {W : ValuationSubring K}
    (r : Gauss V W x) (hn : (n : ResidueField V) ≠ 0) : Gauss V W (separated i x) := by
  let _ := r.above.embed.toAlgebra
  let v (j) : W := ⟨_,r.vars j⟩
  let a := separated_mem W.toSubring i r.vars
  apply (r.above.gauss_iff a).mpr
  have e : (fun j => (⟨_,a j⟩ : W)) = separated i v :=
    funext fun j => Subtype.ext (congrFun (separated_map W.subtype i v).symm j)
  change AlgebraicIndependent (ResidueField V) ((residue W) ∘ (fun j => ⟨_,a j⟩))
  rw [e,separated_map]
  exact separated_independent i ((r.above.gauss_iff r.vars).mp r) hn

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
