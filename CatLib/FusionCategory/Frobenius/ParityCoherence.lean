/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:40:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityPairs

/-! # Coherence of the exchange product at a cut unit -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Exchange.Pair
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {k A : Type*} [CommRing k] [Category* A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    {D : Cut k A}
local notation "L" => LinearTensorProduct k A A
local notation "P" => Pair D

theorem hom_assoc (X Y Z : P) :
    hom (α_ X Y Z).hom = (Exchange.assoc X.deg Y.deg X.val Y.val Z.val).hom := rfl

theorem hom_unit_left (X : P) :
    hom (λ_ X).hom = D.u.i ▷ X.val ≫ (λ_ X.val).hom := rfl

theorem hom_ρ₀ {x : L} {hx : D.allowed false x} :
    hom (ρ_ (⟨false,x,hx⟩ : P)).hom = x ◁ D.u.i ≫ (ρ_ x).hom := by
  change x ◁ D.u.i ≫ (x ◁ 𝟙 (𝟙_ L)) ≫ (ρ_ x).hom = _
  erw [whiskerLeft_id,Category.id_comp]

theorem hom_ρ₁ {x : L} {hx : D.allowed true x} :
    hom (ρ_ (⟨true,x,hx⟩ : P)).hom = x ◁ swap.map D.u.i ≫ (ρ_ x).hom := by
  change x ◁ swap.map D.u.i ≫ (x ◁ 𝟙 (𝟙_ L)) ≫ (ρ_ x).hom = _
  erw [whiskerLeft_id,Category.id_comp]

theorem interchange {X Y Z U V W : P} (f : X ⟶ Y) (g : U ⟶ V)
    (h : Y ⟶ Z) (i : V ⟶ W) :
    (f ⊗ₘ g) ≫ (h ⊗ₘ i) = (f ≫ h) ⊗ₘ (g ≫ i) := by
  by_cases a : X.deg = Y.deg
  · by_cases b : Y.deg = Z.deg
    · obtain ⟨r,x,hx⟩ := X
      obtain ⟨s,y,hy⟩ := Y
      obtain ⟨t,z,hz⟩ := Z
      change r = s at a
      change s = t at b
      subst s t
      apply ext
      rw [hom_comp,hom_tensor,hom_tensor,hom_tensor,hom_comp,hom_comp,Functor.map_comp,
        tensorHom_comp_tensorHom]
    · rw [off b h, zero_tensor, comp_zero, comp_zero, zero_tensor]
  · rw [off a f,zero_tensor,zero_comp,zero_comp,zero_tensor]

theorem naturality {X X' Y Y' Z Z' : P} (f : X ⟶ X') (a : Y ⟶ Y') (b : Z ⟶ Z') :
    ((f ⊗ₘ a) ⊗ₘ b) ≫ (α_ X' Y' Z').hom = (α_ X Y Z).hom ≫ (f ⊗ₘ (a ⊗ₘ b)) := by
  by_cases h : X.deg = X'.deg
  · by_cases i : Y.deg = Y'.deg
    · obtain ⟨r,x,hx⟩ := X
      obtain ⟨s,y,hy⟩ := Y
      obtain ⟨r',x',hx'⟩ := X'
      obtain ⟨s',y',hy'⟩ := Y'
      change r = r' at h
      change s = s' at i
      subst r' s'
      apply ext
      rw [hom_comp,hom_comp,hom_tensor,hom_tensor,hom_tensor,hom_tensor,hom_assoc,hom_assoc]
      exact natural r s (hom f) (hom a) (hom b)
    · rw [off i a,tensor_zero,zero_tensor,zero_tensor,tensor_zero,zero_comp,comp_zero]
  · rw [off h f,zero_tensor,zero_tensor,zero_tensor,zero_comp,comp_zero]

theorem triangle_aux (x U y : L) (p : U ⟶ 𝟙_ L) :
    (α_ x U y).hom ≫ x ◁ (p ▷ y ≫ (λ_ y).hom) = (x ◁ p ≫ (ρ_ x).hom) ▷ y := by
  rw [whiskerLeft_comp, ← associator_naturality_middle_assoc, triangle, comp_whiskerRight]

theorem tri (X Y : P) :
    (α_ X (𝟙_ P) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y := by
  obtain ⟨g,x,hx⟩ := X
  cases g
  · apply ext
    rw [hom_comp,hom_assoc,hom_left,hom_unit_left,hom_right,hom_ρ₀]
    exact triangle_aux x D.unit Y.val D.u.i
  · apply ext
    rw [hom_comp,hom_assoc,hom_left,hom_unit_left,hom_right,hom_ρ₁]
    change (α_ x (swap.obj D.unit) (swap.obj Y.val)).hom ≫
      x ◁ swap.map (D.u.i ▷ Y.val ≫ (λ_ Y.val).hom) = _
    erw [Functor.map_comp, ← tensorHom_id, swap_tensor, CategoryTheory.Functor.map_id,tensorHom_id]
    exact triangle_aux x (swap.obj D.unit) (swap.obj Y.val) (swap.map D.u.i)

theorem pent (X Y Z T : P) :
    (α_ X Y Z).hom ▷ T ≫ (α_ X (Y ⊗ Z) T).hom ≫ X ◁ (α_ Y Z T).hom =
      (α_ (X ⊗ Y) Z T).hom ≫ (α_ X Y (Z ⊗ T)).hom := by
  obtain ⟨g,x,hx⟩ := X
  obtain ⟨h,y,hy⟩ := Y
  obtain ⟨i,z,hz⟩ := Z
  cases g <;> cases h <;> cases i <;> apply ext <;>
    rw [hom_comp,hom_comp,hom_comp,hom_right,hom_left,hom_assoc,hom_assoc,hom_assoc,
      hom_assoc,hom_assoc]
  all_goals exact pentagon _ _ _ _

theorem ru {X Y : P} (f : X ⟶ Y) :
    f ▷ (𝟙_ P) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  by_cases e : X.deg = Y.deg
  · obtain ⟨g,x,hx⟩ := X
    obtain ⟨h,y,hy⟩ := Y
    change g = h at e
    subst h
    cases g
    · apply ext
      rw [hom_comp,hom_comp,hom_right,hom_ρ₀,hom_ρ₀,← whisker_exchange_assoc,
        rightUnitor_naturality,Category.assoc]
    · apply ext
      rw [hom_comp,hom_comp,hom_right,hom_ρ₁,hom_ρ₁]
      erw [← whisker_exchange_assoc,rightUnitor_naturality,Category.assoc]
  · rw [off e f,zero_right,zero_comp,comp_zero]

instance : MonoidalCategory P where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    cases X
    apply ext
    rw [hom_tensor,hom_id,hom_id,CategoryTheory.Functor.map_id,id_tensorHom_id,hom_id]
    rfl
  tensorHom_comp_tensorHom := interchange
  whiskerLeft_id X Y := by
    apply ext
    rw [hom_left,hom_id,CategoryTheory.Functor.map_id,whiskerLeft_id,hom_id]
    rfl
  id_whiskerRight X Y := by
    cases X
    apply ext
    rw [hom_right,hom_id,id_whiskerRight,hom_id]
    rfl
  associator_naturality := naturality
  leftUnitor_naturality {X Y} f := by
    apply ext
    change D.unit ◁ hom f ≫ D.u.i ▷ Y.val ≫ (λ_ Y.val).hom =
      (D.u.i ▷ X.val ≫ (λ_ X.val).hom) ≫ hom f
    rw [whisker_exchange_assoc,leftUnitor_naturality,Category.assoc]
  rightUnitor_naturality := ru
  pentagon := pent
  triangle := tri

instance : MonoidalPreadditive P where
  whiskerLeft_zero := left_zero _ _ _
  zero_whiskerRight := zero_right _ _ _
  whiskerLeft_add f g := by
    apply ext
    rw [hom_left,hom_add,Functor.map_add,MonoidalPreadditive.whiskerLeft_add,
      hom_add,hom_left,hom_left]
  add_whiskerRight {Z X Y} f g := by
    by_cases e : X.deg = Y.deg
    · obtain ⟨r,x,hx⟩ := X
      obtain ⟨s,y,hy⟩ := Y
      change r = s at e
      subst s
      apply ext
      rw [hom_right,hom_add,MonoidalPreadditive.add_whiskerRight,hom_add,hom_right,hom_right]
    · rw [off e f, off e g, add_zero, zero_right,add_zero]

instance : MonoidalLinear k P where
  whiskerLeft_smul X _ _ r f := by
    apply ext
    rw [hom_left,hom_smul,Functor.map_smul,MonoidalLinear.whiskerLeft_smul,hom_smul,hom_left]
  smul_whiskerRight r X Y f Z := by
    by_cases e : X.deg = Y.deg
    · obtain ⟨i,x,hx⟩ := X
      obtain ⟨j,y,hy⟩ := Y
      change i = j at e
      subst j
      apply ext
      rw [hom_right,hom_smul,MonoidalLinear.smul_whiskerRight,hom_smul,hom_right]
    · rw [off e f,smul_zero,zero_right,smul_zero]

end CatLib.Frobenius.Exchange.Pair
