/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:36:00 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.QuotientDual

/-! # Components of quotients of group-theoretical categories (EGNO 9.7.9(ii))

After dualizing the quotient at the chosen column, the construction of
9.7.9(i) applies. Keeping the intermediate multifusion quotient visible
allows the same argument to be reused in 9.8.4 and 9.8.5.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory BlockMorita
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u v w
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [MultifusionCategory k C]
    {D : Type w} [Category.{v} D] [FusionCategory k D]
    {P : Type*} [Category* P] [FusionCategory k P]
    {U : C} [Simple U] (p : Retract U (𝟙_ C))
    (F : D ⥤ C) [F.Additive] [F.Monoidal] [IsTensorFunctor k F]

/-- Given a Morita presentation by P, each diagonal of a quotient is
Morita equivalent to some diagonal of a multifusion quotient of P. -/
theorem HaveEquivalentCenters.exists_quotient_diagonal (centers : HaveEquivalentCenters k D P)
    (dom : IsDominant F) :
    letI := blockFusion k p
    ∃ (B : Type (max u v w)) (_ : Category.{max u v w} B) (_ : MultifusionCategory k B)
      (L : P ⥤ B) (_ : L.Additive) (_ : L.Monoidal) (_ : L.Linear k),
      IsDominant L ∧ ∃ (V : B) (_ : Simple V) (q : Retract V (𝟙_ B)),
        letI := blockFusion k q
        HaveEquivalentCenters k (Block p p) (Block q q) := by
  let := blockFusion k p
  obtain ⟨X,A,_,_,_,_,J,_,_,_,_,src,tgt⟩ := dom.exists_column_embedding p F
  let := isTensorFunctor_of_fusion k J
  obtain ⟨B,_,_,L,_,_,_,d,V,_,q,witness⟩ :=
    (tgt.symm.trans centers).exists_restricted_diagonal J
  let := blockFusion k q
  exact ⟨B,inferInstance,inferInstance,L,inferInstance,inferInstance,inferInstance,
    d,V,inferInstance,q,src.trans witness⟩

/-- EGNO 9.7.9(ii). The diagonal components of an arbitrary multifusion
quotient of a group-theoretical category are group-theoretical. -/
theorem IsGroupTheoreticalFusion.quotient_diagonal (h : IsGroupTheoreticalFusion k D)
    (dom : IsDominant F) :
    letI := blockFusion k p
    IsGroupTheoreticalFusion k (Block p p) := by
  let := blockFusion k p
  obtain ⟨P,pt,centers⟩ := h
  obtain ⟨B,_,_,L,_,_,_,d,V,_,q,witness⟩ := centers.exists_quotient_diagonal p F dom
  let := blockFusion k q
  exact groupTheoretical_of_pointedPartner (pointed_of_dominant_pointed k q L d pt) witness

end CatLib
