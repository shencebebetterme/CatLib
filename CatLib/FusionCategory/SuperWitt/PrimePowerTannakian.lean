/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:36:27 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.PointedPartDescent
public import CatLib.FusionCategory.SuperWitt.PrimeToPartner
public import CatLib.FusionCategory.Dimension.BurnsideSymmetric

/-! # A Tannakian subcategory from an odd prime-power simple (EGNO 9.15.6)

If the pointed part has only transparent simples, the nontransparent
link partner supplies a proper subcategory containing the original
simple. In the other case, split off a nondegenerate pointed factor.
The simple in its centralizer has the original prime-power dimension.
In either case a larger symmetric center already supplies a Tannakian
subcategory, and otherwise induction applies to the smaller rank.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
universe u v

private theorem tannakian_of_primePower_rank (n p : ℕ) (prime : p.Prime) (odd : 2 < p) :
    ∀ {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)],
      Fintype.card (SimpleClass C) = n → SuperCenter ℂ C → IsIntegralFusion (C := C) ℂ →
      ∀ (i : SimpleClass C) {a : ℕ}, 0 < a → fusionFPDim ℂ i.rep = (p^a : ℕ) →
        HasNontrivialTannakianSubcategory ℂ C := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C _ _ _ rank s integral i a pos dim
    have descend (D : ClosedSimpleClasses ℂ C) (small : D < ⊤) (inc : s.F.essImage ≤ D.property)
        (l : SimpleClass D.Category) (hl : fusionFPDim ℂ l.rep.obj = (p^a : ℕ)) :
        HasNontrivialTannakianSubcategory ℂ C := by
      let := BraidedFusionCategory.ofExisting ℂ D.Category
      let := SimpleClass.fintype ℂ D.Category
      rcases s.restrict_or_tannakian D inc with slight | tan
      · obtain ⟨t⟩ := (show Nonempty (SuperCenter ℂ D.Category) from slight)
        have intD : IsIntegralFusion (C := D.Category) ℂ := fun X => (D.fpDim_obj X).symm ▸ integral X.obj
        have hD := ih _ ((D.rank_lt_of_lt_top small).trans_eq rank) rfl t intD l pos
          ((D.fpDim_obj _).trans hl)
        exact hD.map { F := D.property.ι, ff := D.property.fullyFaithfulι }
      · exact tan
    by_cases all : ∀ j : SimpleClass C, IsTensorInvertible j.rep → ∀ V, Centralizes j.rep V
    · obtain ⟨D,small,mem,inc⟩ := s.exists_proper_containing_prime_power integral all prime odd pos i dim
      let l := D.simpleEquiv.symm ⟨i,mem⟩
      have e : (D.simpleEquiv l).val = i := congrArg Subtype.val (D.simpleEquiv.apply_symm_apply _)
      exact descend D small inc l ((fusionFPDim_iso ℂ (D.underlyingRepIso l)).symm.trans (e ▸ dim))
    · push Not at all
      obtain ⟨j,inv,V,noncentral⟩ := all
      rcases s.pointedPart_alternative j inv (fun h => noncentral (h V)) with tan | ⟨D,large,nd,pointed⟩
      · exact tan
      · have small : D.centralizer < ⊤ := by
          apply lt_top_iff_ne_top.mpr
          intro eq
          have one := D.nondegenerate_iff_inf_centralizer.mp nd
          rw [eq,inf_top_eq] at one
          rw [one,ClosedSimpleClasses.fpDim_trivial] at large
          exact lt_irrefl _ large
        have inc : s.F.essImage ≤ D.centralizer.property := by
          intro X hx
          rw [ClosedSimpleClasses.centralizer,centralizerClasses_property]
          exact fun Y _ => (s.transparent X).mp hx Y
        let := BraidedFusionCategory.ofExisting ℂ D.Category
        let := BraidedFusionCategory.ofExisting ℂ D.centralizer.Category
        let := SimpleClass.fintype ℂ D.Category
        let := SimpleClass.fintype ℂ D.centralizer.Category
        obtain ⟨⟨b,l⟩,eq⟩ := (D.multiplicationEquiv nd).surjective i
        have pair := D.multiplicationRepIso nd b l
        change D.multiplicationLabel nd (b,l) = i at eq
        rw [eq] at pair
        have db : fusionFPDim ℂ b.rep.obj = 1 :=
          (fusionFPDim_iso ℂ (D.underlyingRepIso b)).symm.trans
            (fusionFPDim_rep_of_invertible ℂ _ (pointed _ (D.simpleEquiv b).property))
        have h := fusionFPDim_iso ℂ pair
        rw [dim,fusionFPDim_tensor,db,one_mul] at h
        exact descend D.centralizer small inc l h.symm

/-- EGNO 9.15.6. A noninvertible simple of odd prime-power dimension
in an integral slightly degenerate complex fusion category forces a
nontrivial Tannakian subcategory. -/
theorem exists_tannakian_of_prime_power {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (s : SuperCenter ℂ C) (integral : IsIntegralFusion (C := C) ℂ)
    {p a : ℕ} (prime : p.Prime) (odd : 2 < p) (pos : 0 < a)
    (i : SimpleClass C) (dim : fusionFPDim ℂ i.rep = (p^a : ℕ)) :
    HasNontrivialTannakianSubcategory ℂ C := by
  let := SimpleClass.fintype ℂ C
  exact tannakian_of_primePower_rank _ p prime odd rfl s integral i pos dim

end CatLib.SuperCenter
