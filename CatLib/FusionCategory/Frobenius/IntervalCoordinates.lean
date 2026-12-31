/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:24:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CabledIntervals

/-! # Interval operators in tensor coordinates with exterior factors -/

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

open Association Disk Sphere ColoredBraid Limits
attribute [local instance] Abelian.hasFiniteBiproducts finite_end

variable {I : Type*} [Fintype I] {F : I → C} {L : Layout F X} {K : Layout F Y}
    {n r i j a b c d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GroupOf r n) V} {f : FreePair} {s : System C κ}
    {g h : GroupOf r n} {t : BraidingTwist C}

/-- The same cuts as on the whole configuration, with a fixed part
on the left. The functor puts the exterior factors back. -/
def Positioned (ρ : Representation ℂ (GroupOf r n) V) (L : Layout F X)
    (a : ℕ) (H : C ⥤ C) (p : (𝟙_ C ⟶ H.obj X) →ₗ[ℂ] V) : Prop :=
  ∀ {i d u}, L.Acts i d u → Displays ρ p ((ordered r n).t
    (a+L.size-(i+d)) (a+L.size-i)) (H.map u)

theorem Marked.right (R : Layout F Z) (len : L.size+R.size = n)
    {p : (𝟙_ C ⟶ X ⊗ Z) →ₗ[ℂ] V} (m : Marked ρ (L.join R) p) :
    Positioned ρ L 0 (tensorRight Z) p := by
  intro i d u k
  exact m.displays (k.front R) (by omega) (by omega)

theorem Marked.both (A : Layout F Y) (R : Layout F Z) (len : A.size+L.size+R.size = n)
    {p : (𝟙_ C ⟶ (Y ⊗ X) ⊗ Z) →ₗ[ℂ] V} (m : Marked ρ ((A.join L).join R) p) :
    Positioned ρ L A.size (tensorLeft Y ⋙ tensorRight Z) p := by
  intro i d u k
  exact m.displays ((back_acts A k).front R) (by omega) (by omega)

namespace Positioned
variable {H : C ⥤ C} {p : (𝟙_ C ⟶ H.obj X) →ₗ[ℂ] V}

theorem at_cuts (m : Positioned ρ L a H p) {u} (k : L.Acts i d u)
    (l : a+L.size-(i+d) = b) (j : a+L.size-i = c) :
    Displays ρ p ((ordered r n).t b c) (H.map u) := by
  subst b c
  exact m k

variable (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (A : Layout F X) (B : Layout F Y) (D : Layout F Z)
    {q : (𝟙_ C ⟶ H.obj ((X ⊗ Y) ⊗ Z)) →ₗ[ℂ] V}
    (m : Positioned ρ ((A.join B).join D) a H q)

local notation "T" => ordered r n
local notation "θ" => t.θ.hom.app

include m ht in
theorem first_crossing :
    Displays ρ q (crossing T a (a+A.size) (a+A.size+B.size))
      (H.map ((turn X Y).hom ▷ Z)) := by
  have x := m.at_cuts (b := a) (c := a+A.size) (((A.full t ht).front B).front D)
    (by simp only [Layout.join]; omega) (by simp only [Layout.join]; omega)
  have y := m.at_cuts (b := a+A.size) (c := a+A.size+B.size) ((Layout.suffix t ht A B).front D)
    (by simp only [Layout.join]; omega) (by simp only [Layout.join]; omega)
  have h := m.at_cuts (b := a) (c := a+A.size+B.size) (((A.join B).full t ht).front D)
    (by simp only [Layout.join]; omega) (by simp only [Layout.join]; omega)
  apply (x.mul y).cancel
  have e : θ (X ⊗ Y) = (turn X Y).hom ≫ X ◁ θ Y ≫ θ X ▷ Y := by
    exact (t.tensor X Y).trans (congrArg ((turn X Y).hom ≫ ·) (tensorHom_def' (θ X) (θ Y)))
  rw [← H.map_comp,← H.map_comp,← comp_whiskerRight,← comp_whiskerRight,← e]
  exact h

include m ht in
theorem second_crossing :
    Displays ρ q (crossing T (a+A.size) (a+A.size+B.size) (a+A.size+B.size+D.size))
      (H.map ((α_ X Y Z).hom ≫ X ◁ (turn Y Z).hom ≫ (α_ X Y Z).inv)) := by
  have eq := Layout.assoc A B D
  have x := m.at_cuts (b := a+A.size) (c := a+A.size+B.size)
    (by rw [eq]; exact (back_acts A ((B.full t ht).front D)).pre (α_ X Y Z))
    (by simp only [Layout.join]; omega) (by simp only [Layout.join]; omega)
  have y := m.at_cuts (b := a+A.size+B.size) (c := a+A.size+B.size+D.size)
    (by rw [eq]; exact (back_acts A (Layout.suffix t ht B D)).pre (α_ X Y Z))
    (by simp only [Layout.join]; omega) (by simp only [Layout.join]; omega)
  have h := m.at_cuts (b := a+A.size) (c := a+A.size+B.size+D.size)
    (by rw [eq]; exact (Layout.suffix t ht A (B.join D)).pre (α_ X Y Z))
    (by simp only [Layout.join]; omega) (by simp only [Layout.join]; omega)
  apply (x.mul y).cancel
  have e : θ (Y ⊗ Z) = (turn Y Z).hom ≫ Y ◁ θ Z ≫ θ Y ▷ Z := by
    exact (t.tensor Y Z).trans (congrArg ((turn Y Z).hom ≫ ·) (tensorHom_def' (θ Y) (θ Z)))
  simp only [← H.map_comp,Category.assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc]
  rw [e] at h
  simpa only [whiskerLeft_comp,Category.assoc] using h

end Positioned
end Cable


end CatLib.Frobenius.Growth
