/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:39:22 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.BraidingPoints
public import CatLib.FusionCategory.Deformation.AssociatorAlgebra

/-! # The fiber of braided symbols over a given recoupling

Restricting a point along the associator coordinate map forgets the crossing
matrices and any auxiliary parameters. Prescribing the recoupling amounts to
adjoining linear equations to the same ideal of simultaneous symbols.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules
open MvPolynomial

variable {I U : Type z} {M : Type} [Fintype I] [DecidableEq I]
    [Fintype M] [DecidableEq M] (N : Rules I M)

section Coordinates
variable {R : Type z} [CommRing R] (P : Set (MvPolynomial (N.SymbolCoordinate U) R))

/-- Pull back regular functions along the map forgetting the braiding. -/
def associatorToSymbols : N.AssociatorAlgebra R →ₐ[R] N.SymbolAlgebra P := by
  let q := Ideal.Quotient.mk (N.symbolIdeal P)
  let v : AssociatorCoordinate I M → N.SymbolAlgebra P := (q ∘ X) ∘ Sum.inl
  have hv : N.associatorIdeal R ≤ RingHom.ker (aeval (R := R) v) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨e,rfl⟩
    change aeval v (N.associatorPolynomial R e) = 0
    rw [N.aeval_associatorPolynomial]
    change N.symbolResidual (q ∘ X) (.inl e) = 0
    rw [← N.map_symbolResidual]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (.inl (Set.mem_range_self _)))
  exact (Affine.quotientPointEquiv _ _).symm ⟨v,hv⟩

@[simp] theorem associatorToSymbols_X (i : AssociatorCoordinate I M) :
    N.associatorToSymbols P (Ideal.Quotient.mk (N.associatorIdeal R) (X i)) =
      Ideal.Quotient.mk (N.symbolIdeal P) (X (.inl i)) :=
  aeval_X (R := R) (fun j => Ideal.Quotient.mk (N.symbolIdeal P) (X (.inl j))) i

end Coordinates

variable {k : Type z} [Field k] (P : Set (MvPolynomial (N.SymbolCoordinate U) k))
    (K : Type z) [Field K] [Algebra k K]

/-- Restriction to the associator algebra forgets precisely the extra structure. -/
theorem symbolAlgebraEquiv_recoupling (q : N.SymbolAlgebra P →ₐ[k] K) :
    (N.symbolAlgebraEquiv P K q).recoupling =
      N.associatorAlgebraEquiv k K (q.comp (N.associatorToSymbols P)) := by
  apply Recoupling.coordinates_injective
  funext i
  change (N.symbolAlgebraEquiv P K q).coordinates (.inl i) =
    ((N.universalAssociator k).map (q.comp (N.associatorToSymbols P)).toRingHom).coordinates i
  rw [symbolAlgebraEquiv_coordinates, Recoupling.coordinates_map, Function.comp_apply,
    universalAssociator_coordinates]
  exact (congrArg q (N.associatorToSymbols_X P i)).symm

/-- Linear equations on the first block of variables cut out a fiber. -/
def withAssociator (A : N.Recoupling k) : Set (MvPolynomial (N.SymbolCoordinate U) k) :=
  P ∪ Set.range fun i => X (.inl i) - C (A.coordinates i)

theorem withAssociator_finite (A : N.Recoupling k) (h : P.Finite) :
    (N.withAssociator P A).Finite :=
  h.union (Set.finite_range _)

theorem withAssociator_iff (A : N.Recoupling k) (A' : N.Recoupling K)
    (B : BraidingSymbols A') (x : U → K) :
    (∀ p ∈ N.withAssociator P A, aeval (N.symbolPoint A' B x) p = 0) ↔
    (∀ p ∈ P, aeval (N.symbolPoint A' B x) p = 0) ∧ A' = A.map (algebraMap k K) := by
  rw [withAssociator, Set.forall_mem_union, Set.forall_mem_range]
  simp only [map_sub, aeval_X, aeval_C, sub_eq_zero]
  apply and_congr_right
  intro _
  rw [← Recoupling.coordinates_injective.eq_iff, Recoupling.coordinates_map]
  exact funext_iff.symm

/-- The rational points in the fiber are precisely the braidings on the
prescribed recoupling after scalar extension and the allowed parameters. -/
theorem fiber_nonempty_iff (A : N.Recoupling k) :
    (zeroLocus K (N.symbolIdeal (N.withAssociator P A))).Nonempty ↔
    ∃ (B : BraidingSymbols (A.map (algebraMap k K))) (x : U → K),
      ∀ p ∈ P, aeval (N.symbolPoint _ B x) p = 0 := by
  rw [N.symbolZeroLocus_extension_iff]
  constructor
  · rintro ⟨A',B,x,h⟩
    obtain ⟨hp,ha⟩ := (N.withAssociator_iff P K A A' B x).mp h
    subst A'
    exact ⟨B,x,hp⟩
  · rintro ⟨B,x,h⟩
    exact ⟨_,B,x,(N.withAssociator_iff P K A _ B x).mpr ⟨h,rfl⟩⟩

/-- The fiber over any given recoupling has a point over an algebraically
closed extension exactly when its ideal is proper. -/
theorem fiber_ne_top_iff [Finite U] [IsAlgClosed K] (A : N.Recoupling k) :
    N.symbolIdeal (N.withAssociator P A) ≠ ⊤ ↔
    ∃ (B : BraidingSymbols (A.map (algebraMap k K))) (x : U → K),
      ∀ p ∈ P, aeval (N.symbolPoint _ B x) p = 0 :=
  (Affine.polynomial_ne_top_iff_extension _ K).trans (N.fiber_nonempty_iff P K A)

namespace Recoupling

variable {N} (A : N.Recoupling k)

/-- The finite system for a braiding with prescribed associator and no
auxiliary coordinates. -/
def braidingIdeal : Ideal (MvPolynomial (N.SymbolCoordinate PEmpty) k) :=
  N.symbolIdeal (N.withAssociator ∅ A)

theorem braidingIdeal_fg : A.braidingIdeal.FG :=
  N.symbolIdeal_fg _ (N.withAssociator_finite _ A Set.finite_empty)

/-- The points of the fiber are the actual crossing matrices, including
their inverses. No quotient by change of basis is taken. -/
def braidingSymbolsEquiv :
    BraidingSymbols (A.map (algebraMap k K)) ≃ zeroLocus K A.braidingIdeal := by
  let Q := N.withAssociator (U := PEmpty) ∅ A
  let pack : BraidingSymbols (A.map (algebraMap k K)) → N.SymbolSolution Q K :=
    fun B => ⟨_,B,0,(N.withAssociator_iff ∅ K A _ B 0).mpr ⟨by simp,rfl⟩⟩
  refine (Equiv.ofBijective pack ⟨?_,?_⟩).trans (N.symbolPointEquiv Q K)
  · intro B B' e
    apply BraidingSymbols.ext
    funext a b c i j
    exact congrArg (fun s : N.SymbolSolution Q K => s.coordinates (N.rCoord a b c i j)) e
  · rintro ⟨A',B,x,h⟩
    have ha := ((N.withAssociator_iff ∅ K A _ B x).mp h).2
    subst A'
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    exact ⟨B,rfl⟩

end Recoupling

end CatLib.FusionMultiplicity.Rules
