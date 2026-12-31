/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:20:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjustmentPlace

/-! # Combining the changes of basis of two blocks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

variable {s : System C κ} {f : FreePair} (g : Adjustment s f)

namespace Adjustment

def join (a : A ≅ A) (b : B ≅ B) := g.e A B ≪≫ (a ⊗ᵢ b)

theorem join_hom (a : A ≅ A) (b : B ≅ B) :
    (g.join a b).hom = (g.e A B).hom ≫ (a.hom ⊗ₘ b.hom) := rfl

theorem join_natural {a : A ≅ A} {b : B ≅ B} {x : X ≅ X} {y : Y ≅ Y}
    {u : A ⟶ X} {v : B ⟶ Y}
    (p : a.hom ≫ u = u ≫ x.hom) (q : b.hom ≫ v = v ≫ y.hom) :
    (g.join a b).hom ≫ (u ⊗ₘ v) = (u ⊗ₘ v) ≫ (g.join x y).hom := by
  rw [join_hom,join_hom,Category.assoc,tensorHom_comp_tensorHom,p,q,← tensorHom_comp_tensorHom,
    ← Category.assoc,g.natural,Category.assoc]

theorem join_rotation (a : A ≅ A) (b : B ≅ B) (d : D ≅ D) :
    (g.join (g.join a b) d).hom ≫ (s.op A B D f).asHom ≫ (α_ A B D).hom =
      (α_ A B D).hom ≫ (g.join a (g.join b d)).hom := by
  change _ ≫ (s.assoc f A B D).hom = _
  simp only [join_hom]
  have x : ((g.e A B).hom ≫ (a.hom ⊗ₘ b.hom)) ⊗ₘ d.hom =
      ((g.e A B).hom ⊗ₘ 𝟙 D) ≫ ((a.hom ⊗ₘ b.hom) ⊗ₘ d.hom) := by
    rw [tensorHom_comp_tensorHom,Category.id_comp]
  rw [x,Category.assoc,Category.assoc,s.assoc_natural,reassoc_of% (g.law A B D)]
  simp only [tensorHom_comp_tensorHom,Category.id_comp]

theorem join_conjugate (a : A ≅ A) (b : B ≅ B) (x : X ≅ A) :
    g.join (x ≪≫ a ≪≫ x.symm) b =
      whiskerRightIso x B ≪≫ g.join a b ≪≫ (whiskerRightIso x B).symm := by
  apply Iso.ext
  have h := g.join_natural (a := x ≪≫ a ≪≫ x.symm) (b := b)
    (x := a) (y := b) (u := x.hom) (v := 𝟙 B) (by simp) (by simp)
  rw [tensorHom_id] at h
  apply (cancel_mono (whiskerRightIso x B).hom).mp
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact h

end Adjustment
end Cable


end CatLib.Frobenius.Growth
