/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:18:34 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Bicategories

/-! # Morita equivalence for reflective modules over an ordered monoid

Reconstruction proves essential surjectivity. Eilenberg–Watts supplies
the local equivalences. Compatibility with units and relative products
is proved before passing to hom categories. The statement is confined
to ordered modules with an equivariant reflection from the regular one.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered
open CategoryTheory
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]

open RightAction
variable {S T U : Alg P}

/-- The local equivalence sends a bimodule to the functor tensoring with it. -/
def onHom (S T : Alg P) : (S ⟶ T) ≃o (modOf S ⟶ modOf T) :=
  (eilenbergWatts S.alg T.alg).symm

theorem onHom_id (S : Alg P) : onHom S S (𝟙 S) = 𝟙 (modOf S) := by
  apply (onHom S S).symm.injective
  rw [OrderIso.symm_apply_apply]
  exact (evaluate_id S.alg).symm

theorem onHom_comp (x : S ⟶ T) (y : T ⟶ U) :
    onHom S U (x ≫ y) = onHom S T x ≫ onHom T U y := by
  apply (onHom S U).symm.injective
  rw [OrderIso.symm_apply_apply]
  change relative x y = evaluate (thenMap (tensorWith x) (tensorWith y))
  rw [evaluate_comp, evaluate_tensorWith, evaluate_tensorWith]

/-- The Morita comparison on all objects, bimodules and their maps. -/
def comparison (P : Type u) [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P] :
    Alg P ⥤ᵖ Mod P where
  obj := modOf
  map {S T} := onHom S T
  map₂ {S T} _ _ e := homOfLE ((onHom S T).monotone (leOfHom e))
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId S := eqToIso (onHom_id S)
  mapComp x y := eqToIso (onHom_comp x y)
  map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
  map₂_whisker_right _ _ := Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_left_unitor _ := Subsingleton.elim _ _
  map₂_right_unitor _ := Subsingleton.elim _ _

/-- Reconstruction with both directions given by equivariant functors. -/
def reconstruct (M : Mod P) (r : Reflection M.act) :
    Bicategory.Equivalence (modOf ⟨_, r.internalEnd⟩) M :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := r.realize) (g := r.comparison)
    (eqToIso (Subtype.ext (OrderHom.ext _ _ (funext fun x => (r.comparison_realize x).symm))))
    (eqToIso (Subtype.ext (OrderHom.ext _ _ (funext fun x => r.realize_comparison x))))

instance comparison_isBiequivalence : IsBiequivalence (comparison P) where
  onHom S T := {
    faithful := ⟨fun {_ _ _ _} _ => Subsingleton.elim _ _⟩
    full := ⟨fun {x y} e => ⟨homOfLE ((onHom S T).le_iff_le.mp (leOfHom e)),
      Subsingleton.elim _ _⟩⟩
    essSurj := ⟨fun F => ⟨(onHom S T).symm F, ⟨eqToIso ((onHom S T).apply_symm_apply F)⟩⟩⟩ }
  onObjects M := by
    obtain ⟨r⟩ := M.reflective
    exact ⟨⟨_, r.internalEnd⟩, ⟨reconstruct M r⟩⟩

/-- The Morita biequivalence for ordered monoids. -/
def morita (P : Type u) [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P] :
    Biequivalence (Alg P) (Mod P) :=
  ⟨comparison P, comparison_isBiequivalence⟩

end CatLib.TwoCategory.Gray.Ordered
