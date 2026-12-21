/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:49:26 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.UnimodularModules
public import CatLib.TensorCategory.Module.RestrictionDominant

/-! # Tensor structure on restriction along central Hopf algebra maps -/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category Limits Bimonad RightModules Augmented Radford
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {A B : C} [MonObj A] [MonObj B] [ComonObj A] [ComonObj B]
    (a : Data A) (b : Data B) (f : B ⟶ A) [IsMonHom f] [IsComonHom f]
    (w : ∀ X : C, X ◁ f ≫ (a.s X).hom = (b.s X).hom ≫ f ▷ X)

include w in
omit [IsMonHom f] in
theorem restrict_split (X Y : C) :
    (X ⊗ Y) ◁ f ≫ a.split X Y = b.split X Y ≫ (X ◁ f ⊗ₘ Y ◁ f) := by
  rw [Central.split,Central.split,← whiskerLeft_comp_assoc,IsComonHom.hom_comul,
    whiskerLeft_comp,assoc,cross_right X Y f f (w Y),assoc]

def restrictionCore (slide : ∀ X : C, X ◁ f ≫ (a.s X).hom = (b.s X).hom ≫ f ▷ X) :
    letI := a.bimonad
    letI := b.bimonad
    (restrictScalars f).CoreMonoidal := by
  let := a.bimonad
  let := b.bimonad
  refine {
    εIso := Monad.Algebra.isoMk (Iso.refl (𝟙_ C)) ?_
    μIso := fun M N => Monad.Algebra.isoMk (Iso.refl (M.A ⊗ N.A)) ?_
    μIso_hom_natural_left := fun {M N} g L => Monad.Algebra.Hom.ext
      ((comp_id (g.f ▷ L.A)).trans (id_comp _).symm)
    μIso_hom_natural_right := fun {M N} L g => Monad.Algebra.Hom.ext
      ((comp_id (L.A ◁ g.f)).trans (id_comp _).symm)
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · change 𝟙 (𝟙_ C) ▷ B ≫ (𝟙_ C) ◁ f ≫ (𝟙_ C) ◁ ε[A] ≫ (ρ_ _).hom =
      ((𝟙_ C) ◁ ε[B] ≫ (ρ_ _).hom) ≫ 𝟙 _
    rw [id_whiskerRight,id_comp,comp_id,← whiskerLeft_comp_assoc,IsComonHom.hom_counit]
  · change 𝟙 (M.A ⊗ N.A) ▷ B ≫ (M.A ⊗ N.A) ◁ f ≫ a.split M.A N.A ≫ (M.a ⊗ₘ N.a) =
      (b.split M.A N.A ≫ ((M.A ◁ f ≫ M.a) ⊗ₘ (N.A ◁ f ≫ N.a))) ≫ 𝟙 _
    rw [id_whiskerRight,id_comp,comp_id,← assoc,restrict_split a b f slide,assoc,tensorHom_comp_tensorHom]
  · intro M N L
    apply Monad.Algebra.Hom.ext
    change 𝟙 (M.A ⊗ N.A) ▷ L.A ≫ 𝟙 _ ≫ (α_ M.A N.A L.A).hom =
      (α_ M.A N.A L.A).hom ≫ M.A ◁ 𝟙 (N.A ⊗ L.A) ≫ 𝟙 _
    simp
  · intro M
    apply Monad.Algebra.Hom.ext
    change (λ_ M.A).hom = 𝟙 (𝟙_ C) ▷ M.A ≫ 𝟙 _ ≫ (λ_ M.A).hom
    simp
  · intro M
    apply Monad.Algebra.Hom.ext
    change (ρ_ M.A).hom = M.A ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ M.A).hom
    simp

end CatLib.CentralHopf
