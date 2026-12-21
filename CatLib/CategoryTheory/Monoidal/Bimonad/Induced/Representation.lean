/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:07:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Split
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.TensorComonad
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # Representation of the comonad of a left pre-Hopf adjunction -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal]
local notation "H" => F.obj (𝟙_ C)
local notation "G" => U ⋙ F
local notation "d" => l F (𝟙_ C)
local notation "e" => counit a

def comparison [∀ X, IsIso (u a X)] :
    letI := coalgebra F
    a.toComonad ≅ tensorComonad H := by
  let := coalgebra F
  let j : (U ⋙ F) ≅ tensorLeft H := NatIso.ofComponents (fun X => asIso (u a X))
    (fun _ => u_nat a _)
  refine ComonadIso.mk j (fun X => ?_) (fun X => (comultiplications a X).1.symm)
  change u a X ≫ η F ▷ X ≫ (λ_ X).hom = e X
  rw [u_counit_assoc,Iso.inv_hom_id,comp_id]

variable [U.Monoidal] [a.IsMonoidal]

/-- Theorem 6.6. The displayed comonad isomorphism respects the two
comonoidal maps and transports the left coaction on every FX to the right one. -/
theorem representation (h : ∀ X, IsIso (Adjunction.left a (𝟙_ C) X)) :
    letI := coalgebra F
    ∃ b : LaxCentralCoalgebra H, ∃ i : a.toComonad ≅ tensorComonad H,
      (∀ X, u a X ≫ b.s X = v a X) ∧
      (∀ Y, l F Y ≫ b.s (F.obj Y) = r F Y) ∧
      d ≫ b.s H = d ∧
      (∀ X, i.hom.app X = u a X) ∧
      (letI := b.oplax
       i.hom.app (𝟙_ D) ≫ η (tensorLeft H) = η (U ⋙ F) ∧
       ∀ X Y, i.hom.app (X ⊗ Y) ≫ δ (tensorLeft H) X Y =
         δ (U ⋙ F) X Y ≫ (i.hom.app X ⊗ₘ i.hom.app Y)) := by
  have := u_iso a h
  exact ⟨central a,comparison a,slide a,s_free a,cocommutative a,fun _ => rfl,
    comparison_unit a,comparison_tensor a⟩

section
variable [∀ X, IsIso (u a X)] [∀ X, IsIso (v a X)]

omit [U.Monoidal] [a.IsMonoidal] in
instance (X : D) : IsIso (s a X) := by unfold s; infer_instance

def object : Center D := ⟨H,⟨fun X => asIso (s a X),s_tensor a,s_nat a⟩⟩

instance : ComonObj (object a) where
  counit := ⟨η F,fun X => (s_counit a X).symm⟩
  comul := ⟨d,fun X => (s_comul a X).symm⟩
  counit_comul := by apply Center.ext; rw [Center.leftUnitor_inv_f]; exact (coalgebra F).counit_comul
  comul_counit := by apply Center.ext; rw [Center.rightUnitor_inv_f]; exact (coalgebra F).comul_counit
  comul_assoc := Center.ext _ _ (coalgebra F).comul_assoc

instance : IsCommComonObj (object a) where
  comul_comm := Center.ext _ _ (cocommutative a)

end

/-- Corollary 6.7, bundled in the Drinfeld center. -/
def inCenter (h : ∀ X, IsIso (Adjunction.left a (𝟙_ C) X))
    (k : ∀ X, IsIso (Adjunction.right a X (𝟙_ C))) :
    Σ K : Center D, Σ c : ComonObj K, PLift (@IsCommComonObj (Center D) _ _ _ K c) :=
  letI := u_iso a h
  letI := v_iso a k
  ⟨object a,inferInstance,⟨inferInstance⟩⟩

end CatLib.Bimonad.Induced
