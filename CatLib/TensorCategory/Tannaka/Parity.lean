/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:38:43 +08:00
-/
module
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.Abel

/-! # Parity and the Koszul sign

For an involution `p`, the projectors `(1 ± p)/2` split a morphism into
even and odd parts without choosing summands. The sign operator on a tensor
product is `P₊ ⊗ 1 + P₋ ⊗ q`. It negates only the odd–odd component.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory

/-- A natural involution satisfying `p(X ⊗ Y) = p(X) ⊗ p(Y)`. -/
structure Parity (C : Type*) [Category* C] [MonoidalCategory C] where
  app : ∀ X : C, X ⟶ X
  natural : ∀ {X Y : C} (f : X ⟶ Y), f ≫ app Y = app X ≫ f
  square : ∀ X : C, app X ≫ app X = 𝟙 X
  tensor : ∀ X Y : C, app (X ⊗ Y) = app X ⊗ₘ app Y

namespace Parity

section Monoidal
variable {C : Type*} [Category* C] [MonoidalCategory C] (p : Parity C)

/-- The unit component is forced by multiplicativity and invertibility. -/
theorem unit : p.app (𝟙_ C) = 𝟙 _ := by
  have e (X : C) : p.app (𝟙_ C) ▷ X = 𝟙 _ := by
    have h := p.natural (λ_ X).hom
    rw [p.tensor, MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality] at h
    have : IsIso (p.app X) := ⟨p.app X, p.square X, p.square X⟩
    apply (cancel_mono (λ_ X).hom).mp
    apply (cancel_mono (p.app X)).mp
    simpa only [Category.id_comp, Category.assoc] using h.symm
  have h := rightUnitor_naturality (p.app (𝟙_ C))
  rw [e, Category.id_comp] at h
  exact (cancel_epi (ρ_ _).hom).mp (h.symm.trans (Category.comp_id _).symm)

/-- Parity is an involutive natural automorphism of the identity. -/
def natIso : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => ⟨p.app X, p.app X, p.square X, p.square X⟩)
    (fun f => p.natural f)

instance natIso_isMonoidal : NatTrans.IsMonoidal p.natIso.hom where
  unit := by simp [natIso, p.unit]
  tensor X Y := by simp [natIso, p.tensor]

end Monoidal
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  {X Y X' Y' : C}

/-- The projector `P₊ = (1+p)/2`. -/
def even (p : X ⟶ X) : X ⟶ X := (2 : k)⁻¹ • (𝟙 X + p)

/-- The projector `P₋ = (1-p)/2`. -/
def odd (p : X ⟶ X) : X ⟶ X := (2 : k)⁻¹ • (𝟙 X - p)

theorem even_odd (p : X ⟶ X) (hp : p ≫ p = 𝟙 X) : even k p ≫ odd k p = 0 := by
  simp only [even, odd, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
    Preadditive.comp_sub, Category.id_comp, Category.comp_id, hp]
  rw [add_comm p, sub_self, smul_zero]

theorem odd_even (p : X ⟶ X) (hp : p ≫ p = 𝟙 X) : odd k p ≫ even k p = 0 := by
  simp only [even, odd, Linear.smul_comp, Linear.comp_smul, Preadditive.sub_comp,
    Preadditive.comp_add, Category.id_comp, Category.comp_id, hp]
  rw [← smul_add, sub_add_sub_cancel, sub_self, smul_zero, smul_zero]

variable [NeZero (2 : k)]

theorem even_add_odd (p : X ⟶ X) : even k p + odd k p = 𝟙 X := by
  rw [even, odd, ← smul_add, show 𝟙 X + p + (𝟙 X - p) = 𝟙 X + 𝟙 X by abel,
    ← two_smul k, inv_smul_smul₀ (NeZero.ne (2 : k))]

theorem even_even (p : X ⟶ X) (hp : p ≫ p = 𝟙 X) : even k p ≫ even k p = even k p := by
  simpa only [Preadditive.comp_add, even_odd k p hp, add_zero, Category.comp_id] using
    congrArg (even k p ≫ ·) (even_add_odd k p)

theorem odd_odd (p : X ⟶ X) (hp : p ≫ p = 𝟙 X) : odd k p ≫ odd k p = odd k p := by
  simpa only [Preadditive.comp_add, odd_even k p hp, zero_add, Category.comp_id] using
    congrArg (odd k p ≫ ·) (even_add_odd k p)

variable [MonoidalCategory C]

/-- The Koszul sign `(−1)^(|x||y|)` attached to parity operators `p, q`. -/
def sign (p : X ⟶ X) (q : Y ⟶ Y) : X ⊗ Y ⟶ X ⊗ Y :=
  (even k p ⊗ₘ 𝟙 Y) + (odd k p ⊗ₘ q)

omit [NeZero (2 : k)] in
theorem sign_natural (p : X ⟶ X) (q : Y ⟶ Y) (p' : X' ⟶ X') (q' : Y' ⟶ Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (hf : f ≫ p' = p ≫ f) (hg : g ≫ q' = q ≫ g) :
    (f ⊗ₘ g) ≫ sign k p' q' = sign k p q ≫ (f ⊗ₘ g) := by
  simp only [sign, Preadditive.comp_add, Preadditive.add_comp, tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, hg, even, odd, Linear.smul_comp, Linear.comp_smul,
    Preadditive.comp_sub, Preadditive.sub_comp, hf]

omit [NeZero (2 : k)] in
theorem map_sign {D : Type*} [Category* D] [Preadditive D] [MonoidalCategory D] [Linear k D]
    (F : C ⥤ D) [F.LaxMonoidal] [F.Additive] [F.Linear k] (p : X ⟶ X) (q : Y ⟶ Y) :
    Functor.LaxMonoidal.μ F X Y ≫ F.map (sign k p q) =
      sign k (F.map p) (F.map q) ≫ Functor.LaxMonoidal.μ F X Y := by
  simp only [sign, F.map_add, Preadditive.comp_add, Preadditive.add_comp,
    ← Functor.LaxMonoidal.μ_natural, F.map_id, even, odd, F.map_smul, F.map_sub]

variable [MonoidalPreadditive C]

theorem sign_square (p : X ⟶ X) (q : Y ⟶ Y) (hp : p ≫ p = 𝟙 X) (hq : q ≫ q = 𝟙 Y) :
    sign k p q ≫ sign k p q = 𝟙 _ := by
  simp only [sign, Preadditive.comp_add, Preadditive.add_comp, tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, even_even k p hp, odd_odd k p hp, odd_even k p hp,
    even_odd k p hp, hq, MonoidalPreadditive.zero_tensor, zero_add, add_zero,
    ← MonoidalPreadditive.add_tensor, even_add_odd]
  rw [tensorHom_id, id_whiskerRight]

omit [NeZero (2 : k)] in
theorem sign_swap [MonoidalLinear k C] (p : X ⟶ X) (q : Y ⟶ Y) :
    sign k p q = (𝟙 X ⊗ₘ even k q) + (p ⊗ₘ odd k q) := by
  have subR (a b : X ⟶ X) : (a-b) ▷ Y = a ▷ Y - b ▷ Y := (tensorRight Y).map_sub
  have subL (a b : Y ⟶ Y) : X ◁ (a-b) = X ◁ a - X ◁ b := (tensorLeft X).map_sub
  simp only [sign, even, odd, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, subR, subL, Linear.smul_comp, Linear.comp_smul,
    Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp, Preadditive.comp_sub,
    smul_add, smul_sub]
  abel

end Parity
end CatLib
