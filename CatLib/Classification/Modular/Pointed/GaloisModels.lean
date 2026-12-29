/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:08:19 +08:00
-/
module

public import CatLib.Classification.Modular.GaloisRows
public import CatLib.Classification.Modular.Pointed.GaloisTables
public import CatLib.Classification.Modular.PrimeCounts
public import CatLib.FusionCategory.Pointed.GaloisIsometry

/-! # Scalar conjugation on the small pointed models

The finite table of forms and dimension signs gives representatives
for the two quotients of actual realizations, allowing every change of
labels. Scalar conjugation acts by one reduced power on the form column
and leaves the sign column fixed.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed
open CategoryTheory MonoidalCategory FusionTable PointedBraiding
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

theorem root_pow {n : ℕ} [NeZero n] (a : ZMod n) : (root a : ℂ) ^ n = 1 := by
  have u : root a ^ n = 1 := by
    rw [← root_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,root_zero]
  exact congrArg Units.val u

namespace Shape
open RibbonRealization
variable (s : Shape)

/-- Realize each signed index on its graded category, with the specified
fusion ring even when the category is not prime. -/
def modularModel (a : s.Index) : RibbonRealization.Modular.{1,0} s.rule.entry.laws := by
  let l : RibbonLabel := ⟨s,a⟩
  let := SimpleClass.fintype ℂ l.label.Model
  exact ⟨{ C := l.label.Model
           identification := ((categorification_iff_relabels ℂ s.rule.entry.laws).mpr
             l.label.catalog.symm).some
           ribbon := l.ribbon },l.modular⟩

def ribbonParameters : s.Index ≃ Quotient (modularSetoid.{1,0} s.rule.entry.laws) := by
  have c := s.modular_card
  have pn : 0 < Fintype.card s.Index := Fintype.card_pos_iff.mpr ⟨⟨0,0⟩⟩
  let := Nat.finite_of_card_ne_zero (c.trans_ne pn.ne')
  refine Equiv.ofBijective (fun a => Quotient.mk _ (s.modularModel a))
    ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨?_,Nat.card_eq_fintype_card.trans c.symm⟩)
  intro a b e
  have h := (RibbonLabel.ribbon_iff_eq ⟨s,a⟩ ⟨s,b⟩).mp (Quotient.exact e)
  exact eq_of_heq (Sigma.mk.inj h).2

def braidedParameters :
    Fin s.formCount ≃ Quotient (underlyingBraidedSetoid.{1,0} s.rule.entry.laws) := by
  have c : Nat.card (Quotient (underlyingBraidedSetoid.{1,0} s.rule.entry.laws)) =
      s.formCount := (congrArg Prod.fst (LowRankModular.pointed_entryCounts s)).trans
        s.nondegenerate_card
  let := Nat.finite_of_card_ne_zero (c.trans_ne (NeZero.ne _))
  refine Equiv.ofBijective (fun i => Quotient.mk _ (s.modularModel ⟨i,0⟩))
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨?_,(Nat.card_fin _).trans c.symm⟩)
  intro i j e
  have h := (Label.braided_iff_eq ⟨s,i⟩ ⟨s,j⟩).mp (Quotient.exact e)
  exact eq_of_heq (Sigma.mk.inj h).2

private theorem conjugate_test (P Q : RibbonRealization.Modular.{1,0} s.rule.entry.laws)
    {x : s.G → P.val.C} {y : s.G → Q.val.C} (hx : TensorCategory.IsGroupOfSimples x)
    (hy : TensorCategory.IsGroupOfSimples y) (a b : s.Index)
    (hq : ∀ g, (β_ (x g) (x g)).hom = (root ((s.representative a).q g) : ℂ) • 𝟙 _)
    (hq' : ∀ g, (β_ (y g) (y g)).hom = (root ((s.representative b).q g) : ℂ) • 𝟙 _)
    (hd : ∀ g, dimensionSign ℂ hx P.val.ribbon g = root ((s.representative a).sign g))
    (hd' : ∀ g, dimensionSign ℂ hy Q.val.ribbon g = root ((s.representative b).sign g))
    (σ : ℂ ≃+* ℂ) :
    (P.val.ribbon.EquivalentOver ℂ (Q.conjugate σ).val.ribbon ↔
      ∃ i : Fin s.autOrder,
        (∀ g, σ (root ((s.representative b).q (s.move i g))) =
          (root ((s.representative a).q g) : ℂ)) ∧
        ∀ g, (s.representative b).sign (s.move i g) = (s.representative a).sign g) ∧
    (Nonempty (LinearBraidedEquivalence ℂ P.val.C (Q.conjugate σ).val.C) ↔
      ∃ i : Fin s.autOrder, ∀ g, σ (root ((s.representative b).q (s.move i g))) =
        (root ((s.representative a).q g) : ℂ)) := by
  constructor
  · refine (ribbon_equivalent_conjugate_iff hx P.val.ribbon hy Q.val.ribbon
      (q := fun g => root ((s.representative a).q g))
      (q' := fun g => root ((s.representative b).q g)) hq hq' σ).trans ?_
    simp_rw [hd',hd,root_injective.eq_iff]
    constructor
    · rintro ⟨e,h⟩
      obtain ⟨i,rfl⟩ := aut_complete e
      exact ⟨i,h⟩
    · rintro ⟨i,h⟩
      exact ⟨s.aut i,h⟩
  · refine (braided_equivalent_conjugate_iff hx hy
      (q := fun g => root ((s.representative a).q g))
      (q' := fun g => root ((s.representative b).q g)) hq hq' σ).trans ?_
    constructor
    · rintro ⟨e,h⟩
      obtain ⟨i,rfl⟩ := aut_complete e
      exact ⟨i,h⟩
    · rintro ⟨i,h⟩
      exact ⟨s.aut i,h⟩

private theorem diagonal (a : s.Index) (g : s.G) :
    let x := Label.line ⟨s,a.1⟩ g
    (β_ x x).hom = (root ((s.representative a).q g) : ℂ) • 𝟙 _ := by
  rw [s.q_independent a g]
  exact Label.self ⟨s,a.1⟩ g

private theorem conjugate_iff (a b : s.Index) (σ : ℂ ≃+* ℂ) :
    (s.modularModel a).val.ribbon.EquivalentOver ℂ ((s.modularModel b).conjugate σ).val.ribbon ↔
      ∃ i : Fin s.autOrder,
        (∀ g, σ (root ((s.representative b).q (s.move i g))) =
          (root ((s.representative a).q g) : ℂ)) ∧
        ∀ g, (s.representative b).sign (s.move i g) = (s.representative a).sign g :=
  (s.conjugate_test (s.modularModel a) (s.modularModel b)
    (x := Label.line ⟨s,a.1⟩) (y := Label.line ⟨s,b.1⟩)
    (Label.groupOfSimples ⟨s,a.1⟩) (Label.groupOfSimples ⟨s,b.1⟩) a b
    (s.diagonal a) (s.diagonal b) (RibbonLabel.dimension ⟨s,a⟩)
    (RibbonLabel.dimension ⟨s,b⟩) σ).1

theorem ribbon_orbit_iff (a b : s.Index) :
    RibbonOrbit s.rule.entry.laws (s.ribbonParameters a) (s.ribbonParameters b) ↔
      s.GaloisMatch a b := by
  refine (ribbonOrbit_mk (s.modularModel a) (s.modularModel b)).trans ?_
  simp_rw [s.conjugate_iff]
  constructor
  · rintro ⟨σ,i,p,t⟩
    obtain ⟨j,c,w⟩ := CyclotomicProjection.automorphism_power s.modulus σ
    refine ⟨j,c,i,fun g => root_injective (Units.ext ?_),t⟩
    rw [root_nsmul,Units.val_pow_eq_pow_val,← w _ (root_pow _)]
    exact p g
  · rintro ⟨j,c,i,p,t⟩
    obtain ⟨σ,w⟩ := CyclotomicProjection.power_automorphism (NeZero.pos _) c
    refine ⟨σ.toRingEquiv,i,fun g => (w _ (root_pow _)).trans ?_,t⟩
    rw [← Units.val_pow_eq_pow_val,← root_nsmul,p]

theorem braided_orbit_iff (i j : Fin s.formCount) :
    BraidedOrbit s.rule.entry.laws (s.braidedParameters i) (s.braidedParameters j) ↔
      s.GaloisMatch ⟨i,0⟩ ⟨j,0⟩ := by
  rw [← s.ribbon_orbit_iff]
  let a : s.Index := ⟨i,0⟩
  let b : s.Index := ⟨j,0⟩
  refine (braidedOrbit_mk (s.modularModel a) (s.modularModel b)).trans
    (Iff.trans ?_ (ribbonOrbit_mk (s.modularModel a) (s.modularModel b)).symm)
  apply exists_congr
  intro σ
  have p := s.conjugate_test (s.modularModel a) (s.modularModel b)
    (x := Label.line ⟨s,i⟩) (y := Label.line ⟨s,j⟩)
    (Label.groupOfSimples ⟨s,i⟩) (Label.groupOfSimples ⟨s,j⟩) a b
    (s.diagonal a) (s.diagonal b) (RibbonLabel.dimension ⟨s,a⟩)
    (RibbonLabel.dimension ⟨s,b⟩) σ
  rw [p.1,p.2]
  apply exists_congr
  intro e
  exact (and_iff_left (fun g => (s.sign_zero j (s.move e g)).trans (s.sign_zero i g).symm)).symm

end Shape
end CatLib.LowRankPointed
