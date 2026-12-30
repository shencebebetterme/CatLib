/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:06:53 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimeLines
public import CatLib.FusionCategory.Grading.PointedEmbedding
public import CatLib.FusionCategory.Grading.PrimeSymmetry

/-! # A symmetry criterion in dimension the product of two primes

The rank bound guarantees that some square of an action functor moves
a line of the prime quotient. No positive structure or commutativity
of the Grothendieck ring is required.
-/

@[expose] public section
namespace CatLib.FusionTable.DiagonalSupport
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {n : ℕ}
    {t : FusionTable n} (a : t.DiagonalSupport)
    {e : Fin n ≃ SimpleClass C} (h : categoryTable ℂ e = t)

include a h

/-- The pointed subcategory of the center reconstructs a central embedding
of the prescribed order, fully faithful after forgetting half-braidings. -/
theorem central_embedding_of_prime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (odd : Odd p) (units : Nat.card (Skeleton C)ˣ = p)
    (dim : fusionGlobalFPDim (C := C) ℂ = ↑(p*q)) :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H),
      Nat.card H = p ∧ IsPointedTensorCategory (C := FDRep ℂ H) ∧
      ∃ (J : FDRep ℂ H ⥤ Center C) (_ : J.Braided), J.Additive ∧ J.Linear ℂ ∧
        (J ⋙ Center.forget C).Full ∧ (J ⋙ Center.forget C).Faithful := by
  let := Fintype.ofEquiv (Fin n) e
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨mass,tan⟩ := a.central_tannakian_of_prime h hp hq odd units (r := 0) (s := 1)
    (by simpa only [zero_add,pow_one] using dim)
  obtain ⟨H,group,finite,card,pt,J⟩ :=
    pointed_embedding tan (a.pointed_forget_full h)
  exact ⟨H,group,finite,Nat.cast_injective (R := ℝ) (card.trans mass),pt,J⟩

/-- An actual symmetry on any realization satisfying the numerical conditions. -/
theorem symmetric_of_prime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (odd : Odd p) (co : p.Coprime q) (small : (n - p) * 2 < q - 1)
    (units : Nat.card (Skeleton C)ˣ = p)
    (dim : fusionGlobalFPDim (C := C) ℂ = ↑(p*q)) :
    Nonempty (SymmetricCategory C) := by
  let := Fintype.ofEquiv (Fin n) e
  obtain ⟨H,group,finite,card,_,J,b,f,l,full,faithful⟩ :=
    a.central_embedding_of_prime_product h hp hq odd units dim
  exact Deequivariantization.symmetric_of_prime_quotient hq
    (by rw [card,dim,Nat.cast_mul]) (units.symm ▸ co)
    (by rw [← Fintype.card_congr e,Fintype.card_fin,units]; exact small) J

end CatLib.FusionTable.DiagonalSupport
