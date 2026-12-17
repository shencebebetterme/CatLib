/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:17:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardClass
public import CatLib.FusionCategory.Morita.ProductRepresentatives

/-! # Associative products from normalized Brauer–Picard classes

A normalized family of classes only specifies the value of `[M_g]`.
The equalities `[M_g] ⊠ [M_h] = [M_(gh)]` may have been witnessed on
different representatives for every pair. One can choose the bimodules
simultaneously, realize the products on them, and test whether the
products can be chosen with balanced associativity isomorphisms.

See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.InvertibleBimoduleClass
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {G : Type u} [Group G] {c : G → InvertibleBimoduleClass.{u+1,u} k C C}

/-- Choose all products on a prescribed family of representatives with
the regular bimodule in degree `1`. -/
theorem IsMultiplicative.exists_products_on (t : IsMultiplicative c)
    (M : G → InvertibleBimoduleRepresentative.{u+1,u} k C C)
    (h₁ : (M 1).val = FiniteSemisimpleBimoduleCategory.regular k C)
    (h : ∀ g, of (M g) = c g) :
    ∃ P : PicardMultiplication k G C, P.piece = (fun g => (M g).val) ∧ P.classOf = c := by
  have q : IsMultiplicative (fun g => of (M g)) := (funext h).symm ▸ t
  let p : PicardMultiplication k G C := {
    piece := fun g => (M g).val
    one := h₁
    product := fun g l => Classical.choice ((isMultiplicative_of_iff M).mp q g l) }
  exact ⟨p,rfl,funext h⟩

/-- A normalized multiplicative family admits a simultaneous choice of
representatives and universal products. -/
theorem IsMultiplicative.exists_picardMultiplication (t : IsMultiplicative c)
    (h₁ : c 1 = regular k C) : ∃ P : PicardMultiplication k G C, P.classOf = c := by
  obtain ⟨M,hM,h⟩ := exists_representatives_at_one
    ⟨_, FiniteSemisimpleBimoduleCategory.regular_hasInverse⟩ h₁
  obtain ⟨P,_,e⟩ := t.exists_products_on M (congrArg Subtype.val hM) h
  exact ⟨P,e⟩

/-- A family admits a normalized multiplication system precisely when it
takes the unit to the regular class and respects the product relation. -/
theorem exists_picardMultiplication_iff :
    (∃ P : PicardMultiplication k G C, P.classOf = c) ↔
      c 1 = regular k C ∧ IsMultiplicative c := by
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨P.classOf_one, P.classOf_multiplicative⟩
  · exact fun ⟨h₁,t⟩ => t.exists_picardMultiplication h₁

variable [IsAlgClosed k] [CharZero k]

/-- For normalized multiplicative classes, `O₃ = 0` is equivalent to the
existence of actual binary products with balanced reassociations. -/
theorem IsMultiplicative.obstruction₃_eq_zero_iff_products (t : IsMultiplicative c)
    (h₁ : c 1 = regular k C) :
    t.onLift.obstruction₃ = 0 ↔ ∃ P : PicardMultiplication k G C,
      P.classOf = c ∧ ∃ a : P.Reassociation, P.CompatibleReassociation a := by
  constructor
  · intro h
    obtain ⟨P,e⟩ := t.exists_picardMultiplication h₁
    obtain ⟨Q,f,a,ha⟩ := P.obstruction₃_eq_zero_iff_products.mp
      ((t.obstruction₃_eq_zero_iff_presentation P e).mp h)
    exact ⟨Q,f.trans e,a,ha⟩
  · rintro ⟨P,e,a,ha⟩
    exact t.obstruction₃_eq_zero_of_reassociation P e ha

/-- The same criterion holds with *all* the underlying bimodules prescribed.
Only the pairings and reassociations have to be chosen. -/
theorem IsMultiplicative.obstruction₃_eq_zero_iff_products_on (t : IsMultiplicative c)
    (M : G → InvertibleBimoduleRepresentative.{u+1,u} k C C)
    (h₁ : (M 1).val = FiniteSemisimpleBimoduleCategory.regular k C)
    (h : ∀ g, of (M g) = c g) :
    t.onLift.obstruction₃ = 0 ↔ ∃ P : PicardMultiplication k G C,
      P.piece = (fun g => (M g).val) ∧ ∃ a : P.Reassociation, P.CompatibleReassociation a := by
  constructor
  · intro z
    obtain ⟨P,f,e⟩ := t.exists_products_on M h₁ h
    obtain ⟨j,a,ha⟩ := P.obstruction₃_eq_zero_iff_reassociation.mp
      ((t.obstruction₃_eq_zero_iff_presentation P e).mp z)
    exact ⟨P.realizing j,f,a,ha⟩
  · rintro ⟨P,f,a,ha⟩
    apply t.obstruction₃_eq_zero_of_reassociation P _ ha
    funext g
    exact (congrArg of (show (⟨P.piece g,P.hasInverse g⟩ :
      InvertibleBimoduleRepresentative k C C) = M g from Subtype.ext (congrFun f g))).trans (h g)

end CatLib.InvertibleBimoduleClass
