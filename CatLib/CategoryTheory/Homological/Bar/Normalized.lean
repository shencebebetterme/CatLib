/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:00:55 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Degeneracy

/-! # Normalized cochains in the comonad bar complex

A positive degree cochain must vanish on each insertion of the
comultiplication. Test the innermost degeneracy separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] (G : Comonad C)
local notation "∂" => d (Comonad.ε G)
local notation "P" => power (Comonad.toFunctor G)
local notation "T" => term (Comonad.toFunctor G)
variable {X Y Z W : C} {m n i : ℕ}

/-- Vanishing on all degeneracies. -/
def Normalized : (n : ℕ) → {X Y : C} → (T (n+1) X ⟶ Y) → Prop
  | 0, _, _, _ => True
  | n+1, X, _, f => Normalized n (X := G.obj X) f ∧ (P n).map (G.δ.app X) ≫ f = 0

theorem normalized_succ (f : T (n+2) X ⟶ Y) :
    Normalized G (n+1) f ↔
      Normalized G n (X := G.obj X) f ∧ (P n).map (G.δ.app X) ≫ f = 0 := Iff.rfl

theorem normalized_one [Epi (G.ε.app (G.obj X))] (g : G.obj (G.obj X) ⟶ Y)
    (hg : ∂ 2 X ≫ g = 0) : Normalized G 1 (X := X) g :=
  ⟨True.intro, one_normalized G g hg⟩

variable {G}

namespace Normalized

theorem zsmul {f : term G.toFunctor (n+1) X ⟶ Y} (hf : Normalized G n f) (a : ℤ) :
    Normalized G n (a • f) := by
  induction n generalizing X with
  | zero => trivial
  | succ n ih =>
    exact ⟨ih hf.1, by rw [Preadditive.comp_zsmul, hf.2, smul_zero]⟩

theorem reindex {f : term G.toFunctor (n+1) X ⟶ Y} (hf : Normalized G n f) (e : m = n) :
    Normalized G m (Bar.reindex G X e ≫ f) := by
  subst m
  simpa only [Bar.reindex, eqToHom_refl, id_comp]

theorem pre {f : term G.toFunctor (n+1) Y ⟶ Z} (hf : Normalized G n f) (a : X ⟶ Y) :
    Normalized G n ((power G.toFunctor (n+1)).map a ≫ f) := by
  induction n generalizing X Y with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih hf.1 (G.map a), ?_⟩
    rw [map_succ, map_succ, ← assoc, ← CategoryTheory.Functor.map_comp,
      ← G.delta_naturality, CategoryTheory.Functor.map_comp, assoc, hf.2, comp_zero]

theorem coextended {f : term G.toFunctor (n+1) Y ⟶ Z} (hf : Normalized G n f)
    (a : G.obj X ⟶ Y) : Normalized G n ((power G.toFunctor n).map (coextend G a) ≫ f) := by
  cases n with
  | zero => trivial
  | succ n =>
    refine ⟨pre hf.1 (coextend G a), ?_⟩
    have eq : G.δ.app X ≫ G.map (coextend G a) = coextend G a ≫ G.δ.app Y := by
      rw [coextend, CategoryTheory.Functor.map_comp, G.coassoc_assoc, assoc, G.delta_naturality]
    rw [map_succ, ← assoc, ← CategoryTheory.Functor.map_comp, eq,
      CategoryTheory.Functor.map_comp, assoc, hf.2, comp_zero]

end Normalized

attribute [local instance] powerAdditive
namespace Normalized

variable [G.toFunctor.Additive]

theorem extend {g : term G.toFunctor (m+1) X ⟶ Y}
    {f : term G.toFunctor (n+1) Y ⟶ Z} (hg : Normalized G m g) (hf : Normalized G n f) :
    Normalized G (n+m) (extendAt G n m g ≫ f) := by
  induction m generalizing X with
  | zero => exact hf.coextended g
  | succ m ih =>
    refine ⟨ih hg.1, ?_⟩
    rw [← assoc, extendAt_succ]
    cases m with
    | zero =>
      have eq : G.δ.app X ≫ coextend G (X := G.obj X) g = 0 := by
        rw [coextend, ← G.coassoc_assoc, ← CategoryTheory.Functor.map_comp]
        erw [hg.2, G.toFunctor.map_zero, comp_zero]
      erw [extendAt_zero, ← CategoryTheory.Functor.map_comp, eq,
        CategoryTheory.Functor.map_zero, zero_comp]
    | succ m =>
      rw [extendAt_succ]
      erw [extendAt_map G n m (G.δ.app X) g, hg.2, extendAt_zero_map, zero_comp]

theorem product {g : term G.toFunctor (m+1) X ⟶ Y}
    {f : term G.toFunctor (n+1) Y ⟶ Z} (hg : Normalized G m g) (hf : Normalized G n f) :
    Normalized G (m+n) (liftMap G m g n ≫ f) := by
  rw [liftMap, Preadditive.zsmul_comp, assoc]
  exact ((hg.extend hf).reindex (Nat.add_comm m n)).zsmul _

end Normalized

end CatLib.Bar
