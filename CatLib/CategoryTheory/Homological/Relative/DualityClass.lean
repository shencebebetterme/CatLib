/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:14:06 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.TransferClass
public import CatLib.CategoryTheory.Homological.Bar.Interchange

/-! # Evaluation on classes for an explicit projection of bar complexes
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MonoidalCategory
namespace Bar

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
  {U : C ⥤ D} {L : D ⥤ C} [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (a : L ⊣ U) (k : Type*) [CommRing k] [Linear k C]

local notation "P" => augmented (Adjunction.counit a)
local notation "r" => resolution a

variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [MonoidalLinear k C]
  [MonoidalCategory D] [U.Monoidal] (X Y : C) (n : ℕ)

/-- Any projection commuting with the counit gives the canonical map
on relative Ext from the tensor adjunction. -/
theorem rightAdjunction_classOf (V V' : C) [ExactPairing V V']
    (b : Interchange a.counit a.counit (tensorRight V))
    (f : (P (X ⊗ V)).cocycles k Y n) (g : (P X).cocycles k (Y ⊗ V') n)
    (h : (b.iterate (n+1) X).hom ≫ (tensorRightHomEquiv _ V V' Y).symm g.val = f.val) :
    rightAdjunction a k X Y n V V' ((P (X ⊗ V)).classOf k Y n f) =
      (P X).classOf k _ n g := by
  let t : ((P X).map (tensorRight V)).cocycles k Y n :=
    ⟨(tensorRightHomEquiv _ V V' Y).symm g.val, by
      change (P X).d (n+1) ▷ V ≫ _ = 0
      rw [← tensorRightHomEquiv_symm_naturality, show (P X).d (n+1) ≫ g.val = 0 from g.property]
      exact map_zero (tensorRightHomLinearEquiv k _ V V' Y).symm⟩
  unfold rightAdjunction
  rw [LinearEquiv.trans_apply]
  apply Eq.trans _ ((P X).rightTransfer_classOf k V V' Y n t g
    ((tensorRightHomEquiv _ V V' Y).apply_symm_apply _))
  apply congrArg
  apply (Augmented.resolutionEquiv k ((r X).right V) (r (X ⊗ V)) (Iso.refl _) Y n).eq_symm_apply.mp
  exact (Augmented.pull_classOf k (r (X ⊗ V)) ((r X).right V)
    (fun j => (b.iterate j X).hom) (fun j => b.differential j X) t f h).symm

/-- In particular the map obtained using evaluation agrees on the nose
with the abstract rigidity isomorphism of relative Ext modules. -/
theorem toUnit_classOf (b : Interchange a.counit a.counit (tensorRight (ᘁY)))
    (f : (P X).cocycles k Y n) (g : (P (X ⊗ ᘁY)).cocycles k (𝟙_ C) n)
    (h : (b.iterate (n+1) X).hom ≫ f.val ▷ (ᘁY) ≫ ε_ (ᘁY) Y = g.val) :
    toUnit a k X Y n ((P X).classOf k Y n f) = (P (X ⊗ ᘁY)).classOf k _ n g := by
  let t : (P X).cocycles k (𝟙_ C ⊗ Y) n :=
    ⟨f.val ≫ (λ_ Y).inv, by
      change (P X).d (n+1) ≫ _ = 0
      rw [← assoc, show (P X).d (n+1) ≫ f.val = 0 from f.property, zero_comp]⟩
  have ht : (b.iterate (n+1) X).hom ≫
      (tensorRightHomEquiv _ (ᘁY) Y (𝟙_ C)).symm t.val = g.val := by
    rw [← h]
    congr 1
    change (f.val ≫ (λ_ Y).inv) ▷ (ᘁY) ≫ (α_ _ _ _).hom ≫
      (𝟙_ C) ◁ ε_ (ᘁY) Y ≫ (ρ_ _).hom = _
    simp [← unitors_equal]
  unfold toUnit
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.trans_apply, rightAdjunction_classOf a k X _ n _ _ b g t ht]
  exact ((P X).targetTransfer_classOf k _ n (λ_ Y) t f (by
    change (f.val ≫ (λ_ Y).inv) ≫ (λ_ Y).hom = _
    rw [assoc, Iso.inv_hom_id, comp_id])).symm

end Bar

end CatLib
