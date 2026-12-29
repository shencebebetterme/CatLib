/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:00:07 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomModuleFunctor
public import CatLib.TensorCategory.Module.ActionRelativeCenter

/-! # Restricting module functors along two action presentations

Given a monoidal functor and comparisons of two actions with its
restrictions, transport a module functor between the two restrictions.
The compatibility square also controls interchange between two such
restrictions.
-/

@[expose] public section
noncomputable section
namespace CatLib.LineatorRestriction
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.LeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {M N : Type*} [Category* M] [Category* N]

/-- A functor intertwines a pair of endofunctors. -/
abbrev Move (H : M ⥤ N) (X : (M ⥤ M)ᴹᵒᵖ) (Y : (N ⥤ N)ᴹᵒᵖ) := H ⋙ Y.unmop ⟶ X.unmop ⋙ H

section
variable {H : M ⥤ N} {X X' X'' : (M ⥤ M)ᴹᵒᵖ} {Y Y' Y'' : (N ⥤ N)ᴹᵒᵖ}

/-- Naturality in a pair of endofunctors. -/
def Square (a : Move H X Y) (b : Move H X' Y') (f : X ⟶ X') (g : Y ⟶ Y') : Prop :=
  ∀ m, g.unmop.app (H.obj m) ≫ b.app m = a.app m ≫ H.map (f.unmop.app m)

def pair (a : Move H X Y) (b : Move H X' Y') : Move H (X ⊗ X') (Y ⊗ Y') :=
  Functor.whiskerRight b Y.unmop ≫ Functor.whiskerLeft X'.unmop a

def pull (a : Move H X' Y') (i : X ≅ X') (j : Y ≅ Y') : Move H X Y :=
  Functor.whiskerLeft H j.hom.unmop ≫ a ≫ Functor.whiskerRight i.inv.unmop H

theorem pull_square (a : Move H X' Y') (i : X ≅ X') (j : Y ≅ Y') :
    Square (pull a i j) a i.hom j.hom := by
  intro m
  change _ = (j.hom.unmop.app _ ≫ _ ≫ H.map (i.unmop.inv.app m)) ≫ H.map (i.unmop.hom.app m)
  rw [assoc, assoc, ← H.map_comp, Iso.inv_hom_id_app, H.map_id, comp_id]

variable {a : Move H X Y} {b : Move H X' Y'} {c : Move H X'' Y''}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''}

theorem Square.comp (h : Square a b f g) (u : Square b c f' g') :
    Square a c (f ≫ f') (g ≫ g') := by
  intro m
  change (g.unmop.app _ ≫ g'.unmop.app _) ≫ _ = _ ≫ H.map (f.unmop.app m ≫ f'.unmop.app m)
  rw [assoc, u, ← assoc, h, assoc, H.map_comp]

theorem Square.cancel (u : Square b c f' g') [IsIso f']
    (h : Square a c (f ≫ f') (g ≫ g')) : Square a b f g := by
  intro m
  apply (cancel_mono (H.map ((asIso f').unmop.hom.app m))).mp
  change _ ≫ H.map (f'.unmop.app m) = _ ≫ H.map (f'.unmop.app m)
  rw [assoc, ← u, ← assoc, assoc (a.app _), ← H.map_comp]
  exact h m

theorem Square.tensor {U U' : (M ⥤ M)ᴹᵒᵖ} {V V' : (N ⥤ N)ᴹᵒᵖ} {d : Move H U V} {e : Move H U' V'}
    {i : U ⟶ U'} {j : V ⟶ V'} (h : Square a b f g) (u : Square d e i j) :
    Square (pair a d) (pair b e) (f ⊗ₘ i) (g ⊗ₘ j) := by
  intro m
  rw [tensorHom_def', tensorHom_def']
  change (Y.unmop.map (j.unmop.app (H.obj m)) ≫ g.unmop.app _) ≫
    Y'.unmop.map (e.app m) ≫ b.app _ =
    (Y.unmop.map (d.app m) ≫ a.app _) ≫ H.map (X.unmop.map (i.unmop.app m) ≫ f.unmop.app _)
  rw [assoc, ← g.unmop.naturality_assoc, ← Y.unmop.map_comp_assoc, u,
    Y.unmop.map_comp, assoc]
  erw [h, assoc, H.map_comp]
  rw [← assoc (Y.unmop.map (H.map _)), ← assoc (a.app _)]
  exact congrArg (fun p => Y.unmop.map (d.app m) ≫ p ≫ H.map (f.unmop.app _))
    (a.naturality (i.unmop.app m))

end

variable {E : Type*} [Category* E] [MonoidalCategory E]
    [MonoidalLeftAction E M] [MonoidalLeftAction E N] (H : M ⥤ N) [H.LeftLinear E]
local notation "U" => curriedActionMop E M
local notation "V" => curriedActionMop E N

def lineator (X : E) : Move H ((U).obj X) ((V).obj X) :=
  ⟨μₗ H X, fun _ _ f => μₗ_naturality_right H X f⟩

theorem natural {X Y : E} (f : X ⟶ Y) :
    Square (lineator H X) (lineator H Y) ((U).map f) ((V).map f) :=
  μₗ_naturality_left H f

theorem tensor (X Y : E) :
    Square (pair (lineator H X) (lineator H Y)) (lineator H (X ⊗ Y)) (μ (U) X Y) (μ (V) X Y) := by
  intro m
  change _ = (_ ≫ _) ≫ _
  rw [assoc]
  exact (μₗ_associativity_inv H X Y m).symm

def unit (H : M ⥤ N) : Move H (𝟙_ (M ⥤ M)ᴹᵒᵖ) (𝟙_ (N ⥤ N)ᴹᵒᵖ) := 𝟙 H

theorem unit_square :
    Square (unit H) (lineator H (𝟙_ E)) (ε (U)) (ε (V)) := by
  intro m
  change _ = 𝟙 _ ≫ _
  rw [id_comp]
  exact μₗ_unitality_inv (C := E) H m

variable {W : Type*} [Category* W] [MonoidalCategory W]
    (J : W ⥤ E) [J.Monoidal]

/-- Compatibility of composite translations including an arbitrary
comparison of the two acting objects with a third object. -/
theorem join {X Y Z : W} (f : X ⊗ Y ⟶ Z)
    {A A' : (M ⥤ M)ᴹᵒᵖ} {B B' : (N ⥤ N)ᴹᵒᵖ}
    (a : A ≅ (U).obj (J.obj X)) (b : B ≅ (V).obj (J.obj X))
    (c : A' ≅ (U).obj (J.obj Y)) (d : B' ≅ (V).obj (J.obj Y)) :
    Square (pair (pull (lineator H _) a b) (pull (lineator H _) c d)) (lineator H (J.obj Z))
      ((a.hom ⊗ₘ c.hom) ≫ μ (J ⋙ (U)) X Y ≫ (J ⋙ (U)).map f)
      ((b.hom ⊗ₘ d.hom) ≫ μ (J ⋙ (V)) X Y ≫ (J ⋙ (V)).map f) := by
  rw [comp_μ, comp_μ, assoc, assoc]
  exact ((pull_square _ a b).tensor (pull_square _ c d)).comp <|
    (tensor H _ _).comp ((natural H (μ J X Y)).comp (natural H (J.map f)))

variable {C : Type*} [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (L : C ⥤ W) [L.Monoidal]
    (i : curriedActionMop C M ≅ L ⋙ J ⋙ curriedActionMop E M) [i.hom.IsMonoidal]
    (j : curriedActionMop C N ≅ L ⋙ J ⋙ curriedActionMop E N) [j.hom.IsMonoidal]

abbrev restricted (X : C) :=
  pull (lineator H (J.obj (L.obj X))) (i.app X) (j.app X)

/-- Restrict a lineator along a monoidal functor, with the two
restricted actions identified by monoidal isomorphisms. -/
@[instance_reducible] def lax : H.LaxLeftLinear C where
  μₗ X m := (restricted H J L i j X).app m
  μₗ_naturality_left {X Y} f := by
    apply show Square _ _ ((curriedActionMop C M).map f) ((curriedActionMop C N).map f) from ?_
    apply (pull_square (lineator H (J.obj (L.obj Y))) (i.app Y) (j.app Y)).cancel
    change Square _ _ (_ ≫ i.hom.app Y) (_ ≫ j.hom.app Y)
    rw [i.hom.naturality, j.hom.naturality]
    exact (pull_square _ _ _).comp (natural H (J.map (L.map f)))
  μₗ_naturality_right X {_ _} f := (restricted H J L i j X).naturality f
  μₗ_associativity X Y m := by
    have h : Square (pair (restricted H J L i j X) (restricted H J L i j Y))
        (restricted H J L i j (X ⊗ Y)) (μ (curriedActionMop C M) X Y)
        (μ (curriedActionMop C N) X Y) := by
      apply (pull_square (lineator H _) (i.app _) (j.app _)).cancel
      rw [Iso.app_hom, Iso.app_hom, NatTrans.IsMonoidal.tensor, NatTrans.IsMonoidal.tensor]
      exact join H J (μ L X Y) (i.app X) (j.app X) (i.app Y) (j.app Y)
    apply (cancel_epi (αₗ X Y (H.obj m)).inv).mp
    apply (cancel_mono (H.map (αₗ X Y m).inv)).mp
    rw [Iso.inv_hom_id_assoc, assoc, assoc, ← H.map_comp, Iso.hom_inv_id, H.map_id, comp_id]
    exact h m
  μₗ_unitality m := by
    have h : Square (unit H) (restricted H J L i j (𝟙_ C))
        (ε (curriedActionMop C M)) (ε (curriedActionMop C N)) := by
      apply (pull_square (lineator H _) (i.app _) (j.app _)).cancel
      rw [Iso.app_hom, Iso.app_hom, NatTrans.IsMonoidal.unit, NatTrans.IsMonoidal.unit]
      exact ((unit_square (E := E) H).comp (natural H (ε J))).comp (natural H (J.map (ε L)))
    apply (cancel_epi (λₗ[C] (H.obj m)).inv).mp
    rw [Iso.inv_hom_id, ← assoc]
    have t : (λₗ[C] (H.obj m)).inv ≫ (restricted H J L i j (𝟙_ C)).app m =
        𝟙 _ ≫ H.map (λₗ[C] m).inv := h m
    rw [t, id_comp, ← H.map_comp, Iso.inv_hom_id, H.map_id]

/-- The restricted module functor. -/
def restrict : ModuleFunctor C M N := by
  letI := lax H J L i j
  letI (X : C) (m : M) : IsIso (μₗ H X m) := by
    change IsIso ((j.app X).unmop.hom.app (H.obj m) ≫
      μₗ H (J.obj (L.obj X)) m ≫ H.map ((i.app X).unmop.inv.app m))
    infer_instance
  exact { toFunctor := H, linear := ModuleInternalHom.leftLinearOfIsIso (C := C) H }

end CatLib.LineatorRestriction
