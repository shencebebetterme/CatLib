/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:25:37 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.SemisimpleHopf
public import CatLib.HopfAlgebra.Descent.SemisimpleModel

/-! # Finitely many Hopf specializations, and one dense class

Apply EGNO 9.1.7 to the fibers of a finite free Hopf algebra over
a coefficient ring. A normalized integral ensures semisimplicity in
all fibers. This also applies when the coefficient ring and its
modules live in higher universes than the field of specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Coalgebra BialgebraTable
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (K : Type) [Field K] {A R ι : Type*} [Ring A] [CommRing R] [Fintype ι]

/-- Shrink the algebra of a fiber without changing a single structure constant. -/
theorem small_table [HopfAlgebra K A] [IsSemisimpleRing A] (b : Basis ι K A) :
    ∃ H : FiniteHopfAlgebra K, IsSemisimpleRing H.A ∧
      ∃ c : Basis ι K H.A, ofBasis c = ofBasis b := by
  let : FiniteDimensional K A := Module.Finite.of_basis b
  let B := FiniteBialgebra.ofLarge K A
  let e : B.A ≃ₐc[K] A := FiniteBialgebra.shrinkEquiv K A
  let := transportHopfAlgebra e
  let H : FiniteHopfAlgebra K := { A := B.A }
  exact ⟨H, e.symm.toAlgEquiv.toRingEquiv.isSemisimpleRing,
    b.map e.symm.toLinearEquiv, table_map_equiv b e.symm⟩

variable [HopfAlgebra R A] [Algebra K R] (b : Basis ι R A) (t : A)
  (ht : ∀ x, x * t = Coalgebra.counit (R := R) x • t) (hn : Coalgebra.counit (R := R) t = 1)
include ht hn

theorem specialization_table (x : R →ₐ[K] K) :
    ∃ H : FiniteHopfAlgebra K, IsSemisimpleRing H.A ∧
      ∃ c : Basis ι K H.A, ofBasis c = (ofBasis b).map x.toRingHom := by
  let := x.toRingHom.toAlgebra
  let B := K ⊗[R] A
  let : FiniteDimensional K B := Module.Finite.of_basis (b.baseChange K)
  let : IsSemisimpleRing B := semisimple_specialization K t ht hn
  obtain ⟨H, ss, c, hc⟩ := small_table K (b.baseChange K)
  exact ⟨H, ss, c, hc.trans (ofBasis_baseChange K b)⟩

variable [IsAlgClosed K] [CharZero K] [DecidableEq ι]

/-- The finite-representatives form of 9.1.7 applied to all K-points. -/
theorem finite_specializations :
    ∃ s : Finset (R →ₐ[K] K), ∀ x : R →ₐ[K] K, ∃ y ∈ s,
      Equivalent ((ofBasis b).map x.toRingHom) ((ofBasis b).map y.toRingHom) := by
  choose H hH c hc using specialization_table K b t ht hn
  let (x : R →ₐ[K] K) : IsSemisimpleRing (H x).A := hH x
  obtain ⟨s, hs⟩ := FiniteHopfAlgebra.finite_semisimple_family K H
    (fun x => Module.finrank_eq_card_basis (c x))
  refine ⟨s, fun x => ?_⟩
  obtain ⟨y, hy, he⟩ := hs x
  refine ⟨y, hy, ?_⟩
  rw [← hc x, ← hc y, equivalent_iff]
  exact he

/-- One isomorphism class is dense. The specific representative itself
belongs to the chosen algebraically closed ground field. -/
theorem dense_specialization [IsDomain R] [Algebra.FiniteType K R] :
    ∃ y : R →ₐ[K] K, ∀ a : R,
      (∀ x : R →ₐ[K] K, Equivalent ((ofBasis b).map x.toRingHom)
        ((ofBasis b).map y.toRingHom) → x a = 0) → a = 0 := by
  obtain ⟨s, hs⟩ := finite_specializations K b t ht hn
  let P (y : s) (x : R →ₐ[K] K) :=
    Equivalent ((ofBasis b).map x.toRingHom) ((ofBasis b).map y.val.toRingHom)
  have cover (x : R →ₐ[K] K) : ∃ y, P y x := by
    obtain ⟨y, hy, he⟩ := hs x
    exact ⟨⟨y,hy⟩,he⟩
  obtain ⟨y, hy⟩ := Affine.exists_dense_family K R P cover
  exact ⟨y.val, hy⟩

end CatLib.ScalarDescent
