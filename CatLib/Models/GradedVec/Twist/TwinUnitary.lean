/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:13:27 +08:00
-/
module

public import CatLib.GroupTheory.TwinBlocks
public import CatLib.Models.GradedVec.Twist.EtaleUnitary

/-! # Unitary gauges for block embeddings

For unitary data in the block comparison of Gai, Schafer-Nameki and Warman,
*Twin Algebras: Condensable Algebras beyond Anyons*, arXiv:2605.31602,
Lemma II.5 and Proposition II.11, the change of basis c is automatically
circle-valued on every active line. The product equation makes log|c| an
additive character of a finite group. Values on absent lines may be set to 1.
-/

@[expose] public section
namespace CatLib.TwistedEtaleDatum

variable {G : Type*} [Group G] {ω : G → G → G → ℂˣ}
    {P D : TwistedEtaleDatum ω} {x y a : G} {c c' : G → ℂˣ}

/-- The multiplication coefficient Γₓ(a,b)γ(x⁻¹ax,x⁻¹bx) has norm one
for unitary data, including the extension of γ by 1 outside the support. -/
theorem IsUnitary.norm_blockProduct (hP : P.IsUnitary) (u : IsUnitaryAssociator ω)
    (a b x : G) : ‖(P.blockProduct a b x : ℂ)‖ = 1 := by
  rw [blockProduct, Units.val_mul, norm_mul, conjugationCochain, Units.val_div_eq_div_val,
    Units.val_mul, norm_div, norm_mul, u, u, u, one_mul, div_one, one_mul]
  unfold mulCoeff
  split
  · exact hP.1 _ _
  · simp

/-- A gauge intertwining two unitary products satisfies |c(a)| = 1 on
the finite support xFx⁻¹. The equivariant action equation is unnecessary. -/
theorem MatchesProduct.unitary_on_support [Finite (P.supportAt x)]
    (m : P.MatchesProduct D x y c) (u : IsUnitaryAssociator ω)
    (hP : P.IsUnitary) (hD : D.IsUnitary) (ha : P.active a x) : ‖(c a : ℂ)‖ = 1 := by
  let := Fintype.ofFinite (P.supportAt x)
  let r (b : P.supportAt x) := logModulus (c b)
  have add (b d : P.supportAt x) : r (b*d) = r b + r d := by
    have e := congrArg logModulus (m b.property d.property)
    rw [logModulus_mul, logModulus_mul, logModulus_mul,
      (logModulus_zero_iff _).mpr (hP.norm_blockProduct u _ _ _),
      (logModulus_zero_iff _).mpr (hD.norm_blockProduct u _ _ _), zero_add, add_zero] at e
    exact e
  have e := Equiv.sum_comp (Equiv.mulLeft (⟨a, ha⟩ : P.supportAt x)) r
  simp only [Equiv.coe_mulLeft, add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, add_eq_right] at e
  exact (logModulus_zero_iff _).mp
    ((mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- Changing c off the source support xFx⁻¹ does not change the embedding
conditions. Conjugation by the target stabilizer preserves that support. -/
theorem BlockEmbedding.congr (e : P.BlockEmbedding D x y c)
    (eq : ∀ a, P.active a x → c' a = c a) : P.BlockEmbedding D x y c' := by
  refine ⟨e.stabilizer, e.support, ?_, ?_⟩
  · intro a b ha hb
    rw [eq a ha, eq b hb, eq (a*b) ((P.supportAt x).mul_mem ha hb)]
    exact e.product ha hb
  · intro a t ha ht
    rw [eq a ha, eq _ (P.conjugate_active ha (e.stabilizer ht))]
    exact e.action ha ht

/-- A complex gauge comparing unitary data can be taken in U(1) on all
of G, with the same coefficients on the source block. -/
theorem BlockEmbedding.exists_unitary_eqOn [Finite (P.supportAt x)]
    (e : P.BlockEmbedding D x y c) (u : IsUnitaryAssociator ω)
    (hP : P.IsUnitary) (hD : D.IsUnitary) :
    ∃ c' : G → ℂˣ, (∀ a, ‖(c' a : ℂ)‖ = 1) ∧ P.BlockEmbedding D x y c' ∧
      ∀ a, P.active a x → c' a = c a := by
  classical
  let d (a : G) := if P.active a x then c a else 1
  have eq (a : G) (ha : P.active a x) : d a = c a := ite_eq_left ha
  refine ⟨d, ?_, e.congr eq, eq⟩
  intro a
  by_cases ha : P.active a x
  · rw [eq a ha]
    exact e.product.unitary_on_support u hP hD ha
  · simp [d, ha]

/-- For unitary parameters, an embedding over ℂˣ admits a U(1)-valued gauge. -/
theorem BlockEmbedding.exists_unitary [Finite (P.supportAt x)]
    (e : P.BlockEmbedding D x y c) (u : IsUnitaryAssociator ω)
    (hP : P.IsUnitary) (hD : D.IsUnitary) :
    ∃ c' : G → ℂˣ, (∀ a, ‖(c' a : ℂ)‖ = 1) ∧ P.BlockEmbedding D x y c' := by
  obtain ⟨d, hd, emb, _⟩ := e.exists_unitary_eqOn u hP hD
  exact ⟨d, hd, emb⟩

end CatLib.TwistedEtaleDatum
