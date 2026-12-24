/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:17:08 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.MonadTerm

/-! # Comparison with the Eilenberg–Moore bar complex

Only full faithfulness of monadic comparison is needed for the
cochains between objects in its image.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] {U : C ⥤ D} {L : D ⥤ C}
  (a : L ⊣ U)

local notation "H" => Monad.comparison a
local notation "G" => U ⋙ L
local notation "T" => Adjunction.toMonad a
local notation "S" => Monad.forget (T) ⋙ Monad.free (T)

variable [Preadditive C] [Preadditive D] [U.Additive]
  (k : Type*) [CommRing k] [Linear k C] [Linear k D] [U.Linear k]

attribute [local instance] monadAdditive comparisonAdditive

omit [U.Additive] in
theorem monadLinear : a.toMonad.toFunctor.Linear k where
  map_smul {X Y} f r := by
    have h (t : X ⟶ Y) : a.unit.app X ≫ U.map (L.map t) = t ≫ a.unit.app Y :=
      (a.unit.naturality t).symm
    have e : L.map (r • f) = r • L.map f := by
      apply (a.homEquiv X (L.obj Y)).injective
      rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, h,
        CategoryTheory.Functor.map_smul, Linear.comp_smul, h, Linear.smul_comp]
    change U.map (L.map _) = r • U.map (L.map f)
    rw [e, CategoryTheory.Functor.map_smul]

attribute [local instance] monadLinear

theorem comparisonLinear : (Monad.comparison a).Linear k where
  map_smul {_ _} f r := Monad.Algebra.Hom.ext (U.map_smul r f)

attribute [local instance] comparisonLinear

variable [(Monad.comparison a).Full] [(Monad.comparison a).Faithful] (X Y : C)

def comparisonCochain (n : ℕ) :
    (term (G) (n+1) X ⟶ Y) ≃ₗ[k] (term (S) (n+1) ((H).obj X) ⟶ (H).obj Y) where
  toEquiv := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (H)).homEquiv.trans
    ((comparisonTerm a (n+1) X).symm.homCongr (Iso.refl _))
  map_add' := by
    intro f g
    change ((comparisonTerm a _ X).hom ≫ (H).map (f + g) ≫ 𝟙 _) = _ + _
    simp only [Preadditive.add_comp, CategoryTheory.Functor.map_add, Preadditive.comp_add]
    rfl
  map_smul' := by
    intro r f
    change ((comparisonTerm a _ X).hom ≫ (H).map (r • f) ≫ 𝟙 _) = r • _
    simp only [Linear.smul_comp, CategoryTheory.Functor.map_smul, Linear.comp_smul]
    rfl

theorem comparisonCochain_apply (n : ℕ) (f : term (G) (n+1) X ⟶ Y) :
    comparisonCochain a k X Y n f = (comparisonTerm a (n+1) X).hom ≫ (H).map f :=
  congrArg ((comparisonTerm a (n+1) X).hom ≫ ·) (comp_id ((H).map f))

/-- The bar complexes before and after the comparison functor agree. -/
def monadicIso :
    complex a.counit X k Y ≅ complex (T).adj.counit ((H).obj X) k ((H).obj Y) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (comparisonCochain a k X Y n).toModuleIso)
    (by
      intro n j h
      change n+1 = j at h
      subst j
      simp only [complex, Augmented.complex, CochainComplex.of_d]
      ext f : 2
      change d (T).adj.counit (n+1) ((H).obj X) ≫ comparisonCochain a k X Y n f =
        comparisonCochain a k X Y (n+1) (d a.counit (n+1) X ≫ f)
      rw [comparisonCochain_apply, comparisonCochain_apply, comparisonTerm_d_assoc,
        CategoryTheory.Functor.map_comp])

end CatLib.Bar
