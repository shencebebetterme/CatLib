/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:32:14 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductClasses
public import CatLib.FusionCategory.Grading.PicardProductIso
public import CatLib.FusionCategory.Morita.ProductChange

/-!
# The equivalence relation on systems of products

The center action detects exactly the changes of bimodule coordinates
`J_g` accompanied by balanced linear isomorphisms
`J_(gh)(m ⊠ n) ≅ J_g(m) ⊠ J_h(n)`. Thus the `H²` torsor identifies
precisely the systems of equivalent products in ENO, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.AssociativeProducts
open CategoryTheory MonoidalCategory BraidedAutEquivClass FiniteSemisimpleBimoduleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B] {P : PicardMultiplication k G B}
    (m n : P.AssociativeProducts)

local notation "R" => P.centerRepresentatives

/-- State the intertwining square in the order of passage through the
two bimodules, including the reversal of the two degrees. -/
theorem multiplicative_iff (u : (R).Change (R)) :
    m.comparison.Multiplicative n.comparison u ↔ ∀ g h : G,
      (P.productMap m.comparison (a := g) (b := h) rfl).hom ≫ (u.iso (g*h)⁻¹).hom =
        Functor.whiskerRight (u.iso g⁻¹).hom ((R).F h⁻¹) ≫
          Functor.whiskerLeft ((R).F g⁻¹) (u.iso h⁻¹).hom ≫
            (P.productMap n.comparison (a := g) (b := h) rfl).hom := by
  have test (a b t : G) (e : a*b = t) :
      ((m.comparison.atProduct a b t e).hom ≫ (u.iso t).hom =
        Functor.whiskerRight (u.iso b).hom ((R).F a) ≫
          Functor.whiskerLeft ((R).F b) (u.iso a).hom ≫
            (n.comparison.atProduct a b t e).hom) ↔
      ∀ X, (m.comparison.iso a b).hom.app X ≫ (u.iso (a*b)).hom.app X =
        (u.iso a).hom.app (((R).F b).obj X) ≫ ((R).F a).map ((u.iso b).hom.app X) ≫
          (n.comparison.iso a b).hom.app X := by
    subst t
    simp only [Representatives.Comparisons.atProduct, eqToIso_refl, Iso.trans_refl]
    constructor
    · intro f X
      have eq := NatTrans.congr_app f X
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at eq
      rw [(u.iso a).hom.naturality_assoc] at eq
      exact eq
    · intro f
      apply NatTrans.ext
      funext X
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
      rw [(u.iso a).hom.naturality_assoc]
      exact f X
  constructor
  · exact fun q g h => (test _ _ _ (mul_inv_rev g h).symm).mpr (q _ _)
  · intro q a b
    obtain ⟨h,rfl⟩ := inv_surjective a
    obtain ⟨g,rfl⟩ := inv_surjective b
    exact (test _ _ _ (mul_inv_rev g h).symm).mp (q g h)

private theorem inv_section {I : Type*} [Group I] {D : I → Type*} (f : ∀ i : I, D i⁻¹) :
    ∃ t : ∀ i, D i, ∀ g, t g⁻¹ = f g := by
  have h (i : I) : ∃ x : D i, ∀ g (e : g⁻¹ = i), x = e ▸ f g := by
    obtain ⟨g,rfl⟩ := inv_surjective i
    refine ⟨f g, fun j e => ?_⟩
    have := inv_injective e
    subst j
    rfl
  exact ⟨fun i => (h i).choose, fun g => (h _).choose_spec g rfl⟩

/-- Equality of product classes is precisely equivalence of the actual
universal pairings via one bimodule autoequivalence per degree. -/
theorem classOf_eq_iff_productIso :
    m.classOf = n.classOf ↔ Nonempty ((P.withProducts m.val).ProductIso (P.withProducts n.val)) := by
  let (g : G) := (P.hasInverse g).rightActionDual_isEquivalence
  let (g : G) := ((P.withProducts n.val).hasInverse g).rightActionDual_isEquivalence
  rw [classOf_eq_iff]
  constructor
  · rintro ⟨u,hu⟩
    choose J hJ using fun g => (P.translationFor g).exists_changeEquivalence
      (P.hasInverse g) (u.iso g⁻¹)
    let (g : G) := (P.piece g).functor_linear (P.piece g) (J g).functor
    refine ⟨ProductIso.ofEquivalent J (fun g h => ?_)⟩
    exact ((m.realizes g h).change_iff (n.realizes g h) (P.hasInverse (g*h))
      (u.iso g⁻¹) (u.iso h⁻¹) (u.iso (g*h)⁻¹) (J g) (J h) (J (g*h))
      (hJ g) (hJ h) (hJ (g*h))).mpr ((m.multiplicative_iff n u).mp hu g h)
  · rintro ⟨j⟩
    let α (g : G) := (P.translationFor g).changeIso (P.translationFor g) (j.J g)
    have hα (g : G) : (α g).hom.IsMonoidal := inferInstance
    have e (g : G) := (P.translationFor g).changeIso_preservedBy (P.translationFor g) (j.J g)
    obtain ⟨t,ht⟩ := inv_section (D := fun a => ((R).F a ≅ (R).F a)) α
    have hm (a : G) : (t a).hom.IsMonoidal := by
      obtain ⟨g,rfl⟩ := inv_surjective a
      rw [ht]
      exact hα g
    let u : (R).Change (R) := { iso := t, monoidal := hm }
    refine ⟨u,(m.multiplicative_iff n u).mpr (fun g h => ?_)⟩
    let (g : G) := (P.piece g).functor_linear (P.piece g) (j.J g).functor
    let (g : G) := hα g
    have r := ((m.realizes g h).change_iff (n.realizes g h) (P.hasInverse (g*h))
      (α g) (α h) (α (g*h)) (j.J g) (j.J h) (j.J (g*h))
      (e g) (e h) (e (g*h))).mp ⟨j.i g h,j.linear g h⟩
    simp only [u,ht]
    exact r

end CatLib.PicardMultiplication.AssociativeProducts
