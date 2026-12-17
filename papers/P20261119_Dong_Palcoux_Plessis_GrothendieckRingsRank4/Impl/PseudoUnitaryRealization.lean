/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.GaloisDichotomy
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.Models.RankFour.FibonacciProduct

/-! # Pseudo-unitary categorification of every realizable rank-four table

Corollary 3.2 of Dong–Palcoux–Plessis. A Galois conjugate preserves the
based Grothendieck ring. In the exceptional case the four-line positive
Fibonacci product supplies a realization of the same based ring.
-/
@[expose] public section
noncomputable section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour
universe u v

/-- A witness includes the actual complex fusion category, an isomorphism
of based rings, and the equality of its categorical and Perron dimensions. -/
def HasPseudoUnitaryRealization.{u', v'} {t : FusionTable 4} {unit dual}
    (h : t.Laws unit dual) : Prop :=
  ∃ Q : FusionTable.Realization.{u',v',0} ℂ h, IsPseudoUnitary Q.C

/-- Scalar conjugation preserves the distinguished basis. The underlying
abelian and tensor structures, including the defining relations of K₀,
are the same in both realizations. -/
def conjugateRealization {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}
    (Q : FusionTable.Realization.{u,v,0} ℂ h) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    FusionTable.Realization.{u,v,0} ℂ h := by
  let φ := Q.identification.ringEquiv
  let e := Q.identification.indices
  have basis (i) : φ (h.basedRingData.basis i)=GrothendieckRing.of (e i).rep :=
    Q.identification.on_basis i
  letI := FusionCategory.conjugate (C:=Q.C) σ.toRingEquiv
  exact ⟨Q.C,⟨φ,e,basis⟩⟩

/-- A realization with the Fibonacci-product based ring can be replaced
by the product of two positive Fibonacci categories. -/
theorem positive_realization_of_fibonacci_product {t : FusionTable 4} {unit dual} {h : t.Laws unit dual}
    (Q : FusionTable.Realization.{u,v,0} ℂ h) (eq : Model.fibonacciSquared.Represents Q.C) :
    HasPseudoUnitaryRealization.{1,0} h := by
  let : Fintype (SimpleClass FibonacciProduct.Category) :=
    Fintype.ofEquiv (Fibonacci.Label × Fibonacci.Label) (GradedVec.simpleClassEquiv ℂ)
  obtain ⟨P⟩ := eq
  obtain ⟨F⟩ := FibonacciProduct.represents
  let e := Q.identification.indices.trans (P.indices.symm.trans F.indices)
  let φ := Q.identification.ringEquiv.trans (P.ringEquiv.symm.trans F.ringEquiv)
  let id : Categorification h.basedRingData ℂ FibonacciProduct.Category := {
    indices := e
    ringEquiv := φ
    on_basis := fun i => by
      let j := P.indices.symm (Q.identification.indices i)
      have changeBasis : Q.identification.ringEquiv (h.basedRingData.basis i) = P.ringEquiv (Model.fibonacciSquared.table_laws.basedRingData.basis j) := by
        rw [Q.identification.on_basis,P.on_basis]; simp [j]
      simp only [φ,RingEquiv.trans_apply,changeBasis,RingEquiv.symm_apply_apply,F.on_basis]
      rfl }
  exact ⟨⟨FibonacciProduct.Category,id⟩,FibonacciProduct.pseudoUnitary⟩

/-- Corollary 3.2, allowing any input object and morphism universes.
The two witness universes correspond to the conjugate of the original
category and the explicit four-line model, respectively. -/
theorem pseudoUnitary_realization_of_rank_four {t : FusionTable 4} {unit dual} {h : t.Laws unit dual}
    (Q : FusionTable.Realization.{u,v,0} ℂ h) :
    HasPseudoUnitaryRealization.{u,v} h ∨ HasPseudoUnitaryRealization.{1,0} h := by
  let : Fintype (SimpleClass Q.C) := Fintype.ofEquiv (Fin 4) Q.identification.indices
  have rank : Fintype.card (SimpleClass Q.C)=4 :=
    (Fintype.card_congr Q.identification.indices).symm.trans (Fintype.card_fin _)
  rcases rank_four_galois_dichotomy rank (FusionCenter.simpleDoubleDualIso ℂ) with ⟨σ,pu⟩|⟨_,rep,_⟩
  · exact Or.inl ⟨conjugateRealization Q σ,pu⟩
  · exact Or.inr (positive_realization_of_fibonacci_product Q rep)

/-- Every categorifiable rank-four complex fusion ring in the standard
universes of the models admits a pseudo-unitary categorification. -/
theorem categorifiable_rank_four_has_pseudoUnitary_realization {t : FusionTable 4} {unit dual}
    (h : t.Laws unit dual) (realized : Nonempty (FusionTable.Realization.{1,0,0} ℂ h)) :
    ∃ Q : FusionTable.Realization.{1,0,0} ℂ h, IsPseudoUnitary Q.C := by
  obtain ⟨Q⟩ := realized
  exact (pseudoUnitary_realization_of_rank_four Q).elim id id

end Papers.Rank4
