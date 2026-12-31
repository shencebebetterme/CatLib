/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:47:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TangentContact

/-! # Choosing ramification-controlled directions with prescribed contact -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open MvPolynomial IsLocalRing

variable {k F E J : Type} [Field k] [Field F] [Field E] [Algebra k E] [Algebra F E]
    {V : ValuationSubring E} {t : E} {p m n : ℕ} {x : J → k} {v : J → E} {j : J}

variable {B : MvPolynomial J k} {u : E} {r : ℕ}

/-- A probe before extension to the functions on the cover. -/
structure Test (F : Type) [Field F] [Algebra F E] (V : ValuationSubring E)
    (p m : ℕ) (x : J → k) (j : J) (n : ℕ) (B : MvPolynomial J k) (v : J → E)
    (u : E) (r : ℕ) : Prop where
  center : Center x V v
  rational : ∀ i, v i ^ m ∈ (algebraMap F E).fieldRange
  parameter : Parameter V u
  cop : p.Coprime r
  grid : ∀ a ∈ tame F V (level x m), Value V u r a
  main : ∃ a ∈ tame F V (level x m), a ∈ V ∧ v j = u + a^p
  other : ∀ i, i ≠ j → ∃ a ∈ tame F V (level x m), v i = a^p
  contact : ∃ y, V.valuation y < 1 ∧ aeval v B = y * scale u r p ^ n

variable [IsAlgClosed k] [IsAlgClosed E] [Fact p.Prime] [CharP E p]

theorem Line.test (h : Line k F V t) (pos : 0 < m) (cop : p.Coprime m)
    (x : J → k) (j : J) (n : ℕ) (zero : aeval x B = 0)
    (test : (∀ i, x i ≠ 0) ∨ ∃ i, x i = 0 ∧ X i ∣ B)
    {d : MvPolynomial J k} (nd : d ≠ 0) :
    ∃ v u r, Test F V p m x j n B v u r ∧ aeval v d ≠ 0 := by
  obtain ⟨u,r,g⟩ := h.direction pos cop j x
  have nz (i) : slope p n j u t i ≠ 0 := by
    unfold slope
    split
    · exact g.parameter.ne
    exact pow_ne_zero _ (pow_ne_zero _ h.parameter.ne)
  obtain ⟨c,nc,hit⟩ := avoid x nz nd
  let v := arc p n j u t x c
  let W := tame F V (level x m)
  let G := (algebraMap F E).fieldRange
  have sub : G.toSubring ≤ W.toSubring := by
    rintro _ ⟨a,rfl⟩
    exact W.algebraMap_mem _
  have other (i) (ne : i ≠ j) : ∃ a ∈ G, v i = a^p := by
    obtain ⟨a,e⟩ := IsAlgClosed.exists_pow_nat_eq (x i) (Fact.out : p.Prime).pos
    obtain ⟨b,f⟩ := IsAlgClosed.exists_pow_nat_eq (c i) (Fact.out : p.Prime).pos
    refine ⟨algebraMap k E a + algebraMap k E b * t^(n+1),
      G.add_mem (h.base _) (G.mul_mem (h.base _) (G.pow_mem h.rational _)),?_⟩
    simp only [v,arc,slope,ite_eq_right ne,add_pow_char,mul_pow,← map_pow,e,f]
  refine ⟨v,algebraMap k E (c j) * u,r,
    ⟨centered h g nc,?_,leading_parameter h g nc,g.coprime cop,?_,?_,?_,
      contact h g nc zero test⟩,hit⟩
  · intro i
    by_cases e : i = j
    · subst i
      simpa only [v,arc,slope,ite_true] using g.rational h (c j)
    obtain ⟨a,ma,e⟩ := other i e
    rw [e]
    exact G.pow_mem (G.pow_mem ma _) _
  · intro y hy ny
    obtain ⟨q,e⟩ := g.grid y hy ny
    exact ⟨q,by rw [map_mul,h.constant (nc j),one_mul,e]⟩
  · obtain ⟨a,e⟩ := IsAlgClosed.exists_pow_nat_eq (x j) (Fact.out : p.Prime).pos
    refine ⟨algebraMap k E a,sub (h.base _),h.constants _,?_⟩
    simp only [v,arc,slope,ite_true,← map_pow,e,add_comm]
  intro i ne
  obtain ⟨a,ma,e⟩ := other i ne
  exact ⟨a,sub ma,e⟩

end Axis

end CatLib.Frobenius.External.Companion.Specialization
