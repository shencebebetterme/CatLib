/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:22:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Reconstruction.Restriction
public import CatLib.CategoryTheory.Abelian.FiniteMonadAlgebras

/-! # Linearity and monoidality of the strict comparison for restriction -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory
universe u v

namespace Cut
open ObjectProperty
variable {D : Type*} [Category* D] {P : ObjectProperty D} {T : Monad D}
    (h : ∀ M : T.Algebra, P M.A)

section
variable [MonoidalCategory D] [P.IsMonoidal] [IsBimonad T]

def core : (extend h).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f X := (comp_id (f.f.hom ▷ X.A.obj) |>.trans (id_comp _).symm) |>
    Monad.Algebra.Hom.ext
  μIso_hom_natural_right X f := Monad.Algebra.Hom.ext
    ((comp_id (X.A.obj ◁ f.f.hom)).trans (id_comp _).symm)
  associativity X Y Z := by
    apply Monad.Algebra.Hom.ext
    change 𝟙 (X.A.obj ⊗ Y.A.obj) ▷ Z.A.obj ≫ 𝟙 _ ≫ (α_ X.A.obj Y.A.obj Z.A.obj).hom =
      (α_ _ _ _).hom ≫ X.A.obj ◁ 𝟙 (Y.A.obj ⊗ Z.A.obj) ≫ 𝟙 _
    simp
  left_unitality X := by
    apply Monad.Algebra.Hom.ext
    change (λ_ X.A.obj).hom = 𝟙 (𝟙_ D) ▷ X.A.obj ≫ 𝟙 _ ≫ (λ_ _).hom
    simp
  right_unitality X := by
    apply Monad.Algebra.Hom.ext
    change (ρ_ X.A.obj).hom = X.A.obj ◁ 𝟙 (𝟙_ D) ≫ 𝟙 _ ≫ (ρ_ _).hom
    simp

instance monoidal : (extend h).Monoidal := (core h).toMonoidal
end

variable (k : Type*) [Field k] [Preadditive D] [Linear k D]
    [T.toFunctor.Additive] [T.toFunctor.Linear k]

instance additive : (restrict h).toFunctor.Additive where
  map_add {_ _ f g} := P.ι.map_injective (T.toFunctor.map_add (f := f.hom) (g := g.hom))

instance linear : (restrict h).toFunctor.Linear k where
  map_smul f r := P.ι.map_injective (T.toFunctor.map_smul r f.hom)

instance extend_linear : (extend h).Linear k where
  map_smul _ _ := Monad.Algebra.Hom.ext rfl

end Cut
end CatLib.Bimonad.Fibre
