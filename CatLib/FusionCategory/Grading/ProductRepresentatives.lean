/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:38:20 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductLifts
public import CatLib.FusionCategory.Grading.PicardProductIso
public import CatLib.TensorCategory.Module.ProductTargetCancel

/-! # Changing the representatives of a Brauer–Picard multiplication

A family of bimodule equivalences `J_g : P_g ≃ Q_g` carries the products
of `Q` back to `P` by `m(g,h) = J_(gh)⁻¹ ∘ Q(g,h) ∘ (J_g × J_h)`.
The counits identify the transported products with the original ones,
including their balancing and both outer actions. This is independent
of the existence or choice of reassociations.

See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)}
    [Category.{u} B] [FusionCategory k B] (P Q : PicardMultiplication k G B)
    (J : ∀ g, BimoduleCategoryEquivalence B B (P.piece g).carrier (Q.piece g).carrier)

/-- Pull each product of `Q` back along the chosen equivalences of the pieces.
The object of degree `g*h` is transported along the inverse of `J_(g*h)`. -/
def pullProducts : P.Pairings := by
  letI := fun g => (P.piece g).functor_linear (Q.piece g) (J g).functor
  letI := fun g => (Q.piece g).functor_linear (P.piece g) (J g).symm.functor
  exact fun g h => ((Q.product g h).ofSourceEquivalence (J g) (J h)).ofTargetEquivalence
    (J (g*h)).symm

/-- The counits `J_(gh) J_(gh)⁻¹ ≅ 𝟭` give a comparison on all the pairings. -/
def pullProductIso : (P.withProducts (P.pullProducts Q J)).ProductIso Q := by
  letI := fun g => (P.piece g).functor_linear (Q.piece g) (J g).functor
  letI := fun g => (Q.piece g).functor_linear (P.piece g) (J g).symm.functor
  exact ProductIso.ofEquivalent J (fun g h =>
    ((Q.product g h).ofSourceEquivalence (J g) (J h)).ofTargetEquivalence_symm_cancel (J (g*h)))

/-- If `P` and `Q` represent the same family of bimodule classes, the
pairings of `Q` can be presented on the pieces of `P`. -/
theorem exists_productIso (h : P.classOf = Q.classOf) :
    ∃ m : P.Pairings, Nonempty ((P.withProducts m).ProductIso Q) := by
  let e (g : G) : BimoduleCategoryEquivalence B B (P.piece g).carrier (Q.piece g).carrier :=
    Classical.choice ((InvertibleBimoduleClass.of_eq_iff ⟨P.piece g,P.hasInverse g⟩
      ⟨Q.piece g,Q.hasInverse g⟩).mp (congrFun h g))
  exact ⟨P.pullProducts Q e,⟨P.pullProductIso Q e⟩⟩

/-- Equality of the class families is exactly the condition needed to
change representatives while preserving all pairings up to isomorphism. -/
theorem exists_productIso_iff :
    (∃ m : P.Pairings, Nonempty ((P.withProducts m).ProductIso Q)) ↔ P.classOf = Q.classOf := by
  refine ⟨?_,P.exists_productIso Q⟩
  rintro ⟨m,⟨i⟩⟩
  funext g
  exact (InvertibleBimoduleClass.of_eq_iff ⟨P.piece g,P.hasInverse g⟩
    ⟨Q.piece g,Q.hasInverse g⟩).mpr ⟨i.J g⟩

end CatLib.PicardMultiplication
