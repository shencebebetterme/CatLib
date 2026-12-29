/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:25:37 +08:00
-/
module

public import CatLib.Classification.Modular.MatrixCriteria
public import CatLib.Classification.RankTwo.Modular.Matrices
public import CatLib.Modular.RealizationProduct

/-! # Testing joint modular matrices on four labels

The product case uses two explicit rank-two tests and the product
formulas for both matrices. The other cases are signed metric forms
and the odd-level adjoint template at level seven.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionCenter ModularData
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

variable {I : Type*} {u : I} {S : Matrix I I ℂ} {T : I → ℂ}

/-- A numerical product test. Restricting the input to either axis
recovers that factor: the other factor has both vacuum entries one.
The same numbering must work for both matrices. -/
def RankTwoProductEntries (u : I) (S : Matrix I I ℂ) (T : I → ℂ) : Prop :=
  ∃ e : Fin 2 × Fin 2 ≃ I, e (0,0) = u ∧
    let x := fun i => e (i,0)
    let y := fun j => e (0,j)
    let A := S.submatrix x x
    let B := S.submatrix y y
    let a := T ∘ x
    let b := T ∘ y
    RankTwoEntries (Equiv.refl _) A a ∧ RankTwoEntries (Equiv.refl _) B b ∧
    (∀ i j, S (e i) (e j) = A i.1 j.1 * B i.2 j.2) ∧
    ∀ i, T (e i) = a i.1 * b i.2

theorem RankTwoProductEntries.of_product (e : Fin 2 × Fin 2 ≃ I)
    {A B : Matrix (Fin 2) (Fin 2) ℂ} {a b : Fin 2 → ℂ} (he : e (0,0) = u)
    (h₁ : RankTwoEntries (Equiv.refl _) A a) (h₂ : RankTwoEntries (Equiv.refl _) B b)
    (hs : ∀ i j, S (e i) (e j) = A i.1 j.1 * B i.2 j.2)
    (ht : ∀ i, T (e i) = a i.1 * b i.2) : RankTwoProductEntries u S T := by
  let x := fun i => e (i,0)
  let y := fun j => e (0,j)
  have ha : S.submatrix x x = A := by
    ext i j
    exact (hs (i,0) (j,0)).trans (by dsimp only; rw [show B 0 0 = 1 from h₂.1 0 0,mul_one])
  have hb : S.submatrix y y = B := by
    ext i j
    exact (hs (0,i) (0,j)).trans (by dsimp only; rw [show A 0 0 = 1 from h₁.1 0 0,one_mul])
  have ta : T ∘ x = a := funext fun i =>
    (ht (i,0)).trans (by dsimp only; rw [show b 0 = 1 from h₂.2.1,mul_one])
  have tb : T ∘ y = b := funext fun i =>
    (ht (0,i)).trans (by dsimp only; rw [show a 0 = 1 from h₁.2.1,one_mul])
  refine ⟨e,he,?_⟩
  dsimp only
  rw [ha,hb,ta,tb]
  exact ⟨h₁,h₂,hs,ht⟩

theorem RankTwoProductEntries.realizes (h : RankTwoProductEntries u S T) :
    JointRealizable u S T := by
  obtain ⟨e,rfl,h₁,h₂,hs,ht⟩ := h
  exact JointRealizable.of_product
    ((jointRealizable_rankTwo_iff (Equiv.refl _)).mpr h₁)
    ((jointRealizable_rankTwo_iff (Equiv.refl _)).mpr h₂) e hs ht

private theorem two_by_two {x y : ℕ} (h : x * y = 4 ∧ x < 4 ∧ y < 4) : x = 2 ∧ y = 2 := by
  obtain ⟨a,b,c⟩ := h
  interval_cases x <;> omega

/-- All raw pairs of rank four. No irreducibility hypothesis is needed,
and the pointed and product cases may overlap. -/
theorem jointRealizable_rankFour_iff [Fintype I] (hc : Fintype.card I = 4) :
    JointRealizable u S T ↔
      PointedRows u S T ∨
      (∃ e : Fin 4 ≃ I, e 0 = u ∧ EvenEntries 7 e S T (T (e 1) ^ 5)) ∨
      RankTwoProductEntries u S T := by
  classical
  constructor
  · rintro ⟨C,c,b,r,f,hm,hu,hs,ht⟩
    let := Fintype.ofEquiv I f
    have card : Fintype.card (SimpleClass C) = 4 := (Fintype.card_congr f).symm.trans hc
    by_cases prime : ∀ P : ClosedSimpleClasses ℂ C, (r.pullback P.property.ι).IsModular ℂ →
        P = ClosedSimpleClasses.trivial ℂ ∨ P = ⊤
    · obtain ⟨γ,root⟩ := IsAlgClosed.exists_pow_nat_eq (multiplicativeCentralCharge r)
        (by decide : 0 < 3)
      have h := congruenceData r hm root
      have hp := ((r.isPrimeModular_iff (k := ℂ)).mp ⟨hm,prime⟩).2
      rcases IsCongruenceData.forall_or_exists_or_forall_isInvertibleLabel (categoryRule ℂ C)
          (fusionDualClass ℂ) (fusionUnitClass ℂ) with all | ⟨g,x,hg,hgi,hx⟩ | core
      · exact .inl (pointed_rows_of_dimensions r f hu hs ⟨C,c,b,r,f,hm,hu,hs,ht⟩
          (fun i => h.dim_sq_of_invertible (all i)))
      · exact (h.false_of_card_eq_four_of_mixed hp card hgi hg hx).elim
      · have hn := (h.fusionRuleEquiv_psu2Rule_three hp card core).trans
          (FusionTable.relabels_reindex _ (evenLabels 3))
        exact .inr (.inl (even_entries_of_relabels (k := 7) r f hu hs ht
          (by decide) (by decide) hn))
    · push Not at prime
      obtain ⟨P,hP,nontriv,proper⟩ := prime
      have sizes := P.rank_factors hP nontriv proper
      rw [Nat.card_eq_fintype_card (α := SimpleClass C),card] at sizes
      obtain ⟨a,b⟩ := two_by_two sizes
      obtain ⟨p,hp⟩ := vacuum_numbering (fusionUnitClass ℂ) a
      obtain ⟨q,hq⟩ := vacuum_numbering (fusionUnitClass ℂ) b
      obtain ⟨e,A,a,B,b,he,h₁,h₂,hS,hT⟩ := P.factor_matrices r hm f hu hs ht hP p q hp hq
      exact .inr (.inr (.of_product e he ((jointRealizable_rankTwo_iff (Equiv.refl _)).mp h₁)
        ((jointRealizable_rankTwo_iff (Equiv.refl _)).mp h₂) hS hT))
  · rintro (p | ⟨e,rfl,h⟩ | h)
    · exact (jointRealizable_pointed_iff_rows.mpr p).1
    · exact (h.realizes (by decide)).1
    · exact h.realizes

end CatLib.ModularDatum
