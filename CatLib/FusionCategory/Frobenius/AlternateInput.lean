/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:20:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StandardCyclic

/-! # Arbitrary spellings on a standard disk attachment -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid FullFiber
open Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe u
variable {I : Type u} {K : Type} {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {C : Type} [SmallCategory C] [FusionCategory ℂ C]
    (F : I → D) (E : D ≌ C) [BraidedCategory D] [BraidedCategory C] [E.functor.Braided] [E.functor.Linear ℂ]
    (τ : K ≃ I) {n m : ℕ}



open Sphere Spelling
variable [Fintype I] [Fintype K] {w : Fin n → I} (r : ℕ)
local notation "Q" => modelColors F E τ
local notation "π" => projection r (stabilizer w)
local notation "c" => content w ∘ τ
variable (σ : Representation ℂ (Colored r w) (𝟙_ D ⟶ word F w))
    (action : ∀ g v, σ (projection r (stabilizer w) g) v = v ≫ coloredMove F w g)
    (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ modelColors F E τ) = 𝟙 _)
local notation "L" => standardDisks F E τ r σ action t ht


variable {a b d e : Index K} (u : Spelling a) (v : Spelling b) (x : Spelling d)
    (y : Spelling e) (o : Order w (τ ∘ joined u.seq v.seq x.seq y.seq))
    (hc : content w ∘ τ = content u.seq + content v.seq + content x.seq + content y.seq)

theorem alternate_input (u' : Spelling a) (v' : Spelling b) (x' : Spelling d) (y' : Spelling e)
    (z : 𝟙_ C ⟶ Spelling.four Q u' v' x' y') :
    (spellDisks F E τ r σ action t ht u v x y o hc).toFiber u' v' x' y' z =
      (coordinates F E τ _ _ _ _ o).symm (z ≫ (align Q u' u v' v x' x y' y).hom) := by
  rcases a with ⟨ma,ca,ha⟩
  rcases u with ⟨u,hu⟩
  change Fin ma → K at u
  change content (n := ma) u = ca at hu
  subst ca
  rcases b with ⟨mb,cb,hb⟩
  rcases v with ⟨v,hv⟩
  change Fin mb → K at v
  change content (n := mb) v = cb at hv
  subst cb
  rcases d with ⟨md,cd,hd⟩
  rcases x with ⟨x,hx⟩
  change Fin md → K at x
  change content (n := md) x = cd at hx
  subst cd
  rcases e with ⟨me,ce,he⟩
  rcases y with ⟨y,hy⟩
  change Fin me → K at y
  change content (n := me) y = ce at hy
  subst ce
  change (coordinates F E τ u v x y o).symm ((𝟙 _ ≫ z) ≫ _) = _
  rw [Category.id_comp]
  rfl

theorem alternate_standard (h : Active c a b d e) (z : 𝟙_ C ⟶ Spelling.four Q u v x y) :
    (standardDisks F E τ r σ action t ht a b d e h).toFiber u v x y z =
      (coordinates F E τ _ _ _ _ (Classical.choice (active_order τ _ _ _ _ h))).symm
        (z ≫ (align Q u (chosen a) v (chosen b) x (chosen d) y (chosen e)).hom) :=
  alternate_input F E τ r σ action t ht (chosen a) (chosen b) (chosen d)
    (chosen e) _ (active_content τ _ _ _ _ h) u v x y z

end CatLib.Frobenius.Disk
