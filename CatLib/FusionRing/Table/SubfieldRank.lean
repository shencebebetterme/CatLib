/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:12:01 +08:00
-/
module

public import CatLib.FusionRing.Table.BasedRing
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Data.ZMod.Basic

/-!
# Subfield obstructions to an inclusion of fusion tables

An irreducible polynomial annihilating a regular matrix after reduction makes
the ambient vector space a vector space over the corresponding extension.
This detects the rank obstruction without finding the rational splitting
field of the table. See the subfield argument in Lemma 2.3 of
[Grothendieck rings of complex fusion categories, rank 5](https://hexagonmath.org/pdf/2611.00986v3).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open Polynomial
set_option backward.isDefEq.respectTransparency false

theorem natDegree_dvd_finrank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) {p : K[X]} (hp : Irreducible p) (h : aeval T p = 0) :
    p.natDegree ∣ Module.finrank K V := by
  let : Fact (Irreducible p) := ⟨hp⟩
  let f : AdjoinRoot p →ₐ[K] Module.End K V :=
    Ideal.Quotient.liftₐ (Ideal.span {p}) (aeval T) (by
      intro q hq
      obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hq
      rw [map_mul,h,zero_mul])
  let := Module.compHom V f.toRingHom
  let : IsScalarTower K (AdjoinRoot p) V :=
    ⟨fun r s x => show f (r • s) x = r • f s x by rw [map_smul]; rfl⟩
  exact ⟨Module.finrank (AdjoinRoot p) V,by
    rw [← AdjoinRoot.powerBasis_dim hp.ne_zero,← PowerBasis.finrank,
      Module.finrank_mul_finrank]⟩

theorem natDegree_dvd_rank {K : Type*} [Field K] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) K) {p : K[X]} (hp : Irreducible p) (h : aeval T p = 0) :
    p.natDegree ∣ n := by
  have e := natDegree_dvd_finrank (Matrix.toLinAlgEquiv' T) hp
    (by rw [Polynomial.aeval_algHom_apply, h, map_zero])
  simpa using e

variable {n m : ℕ} [NeZero n] [NeZero m] {t : FusionTable n} {s : FusionTable m}
    {d : Fin n → Fin n}

/-- Restrict the regular representation to the included subring. The dimension
of this representation is the rank of the larger ring. -/
theorem Contains.matrices (h : t.Contains s) (laws : t.Laws 0 d)
    (K : Type*) [CommRing K] :
    ∃ A : Fin m → Matrix (Fin n) (Fin n) K, A 0 = 1 ∧
      ∀ i j, A i * A j = ∑ k, s i j k • A k := by
  obtain ⟨f,u,inj,inside,outside⟩ := h
  let g : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) K :=
    (Int.castRingHom K).mapMatrix
  refine ⟨fun i => g (t.regular (f i)),by simp only [u,laws.regular_unit,map_one],?_⟩
  intro i j
  rw [← map_mul,laws.regular_mul,map_sum]
  symm
  refine Fintype.sum_of_injective f (fun _ _ => inj _ _) _ _ ?_ ?_
  · intro k hk
    rw [outside i j k (fun a e => hk ⟨a,e⟩),Nat.cast_zero,zero_smul,map_zero]
  · intro k
    simp [inside]

end CatLib.FusionTable
