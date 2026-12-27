/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:27:16 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardPrism

@[expose] public section

/-!
# Interpolating changes of Brauer–Picard diagrams

A family of presentations mapping to one diagram extends over the
product of the indexing categories. The arrow labels are taken from
the presentation at the source. On mixed triangles one chooses a
balanced product representing the transported multiplication.
-/

noncomputable section
namespace CatLib.BrauerPicard
open CategoryTheory MonoidalCategory CategoricalGroup.Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4900
set_option synthInstance.maxSize 4096
universe u r t
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {I : Type t} [Category.{r} I]
local notation "S" => products k B
local notation "D" => pentagon k B

open scoped CategoryTheory.Prod
namespace Comparison

/-- Transport the product on a triangle through the three given equivalences. -/
def triangle {M N P M' N' P' : BrauerPicard k B}
    (b : Pairing M' N' P') (e : Change M M') (d : Change N N') (f : Change P P') :
    Σ a : Pairing M N P, Square a b e d f :=
  let t := (ofEquivalence e ⊗ₘ ofEquivalence d) ≫ ofProduct b ≫ inv (ofEquivalence f)
  let a := ofProduct_surjective t
  ⟨a.choose, Classical.choice ((square_iff _ _ _ _ _).mpr (by
    rw [a.choose_spec]
    simp [t]))⟩

variable {L : Type*} [Category* L] [DecidableEq L]
    {x : L → DiagramFrame (products k B) I} {y : (pentagon k B).Diagram I}
    (z : ∀ i, Comparison (x i) y)

def joinedTriangle (i j : L) {a b c : I} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) :
    Σ m : Pairing ((x i).obj f) ((x j).obj g) ((x i).obj h),
      Square m (y.comp p) ((z i).J f) ((z j).J g) ((z i).J h) :=
  if w : i = j then by
    subst j
    exact ⟨_, (z i).change p⟩
  else triangle _ _ _ _

/-- A common frame with prescribed restrictions on all horizontal slices. -/
def joinedFrame : DiagramFrame (products k B) (I × L) where
  obj {a _} f := (x a.2).obj f.1
  comp {a b _} {_ _ _} p := (joinedTriangle z a.2 b.2 (congrArg (fun u => u.1) p)).1

/-- Pull the constant family back to the common frame. -/
def joined : Comparison (joinedFrame z) (y.comap (CategoryTheory.Prod.fst I L)) where
  J {a _} f := (z a.2).J f.1
  change {a b _} {_ _ _} p := (joinedTriangle z a.2 b.2 (congrArg (fun u => u.1) p)).2

theorem joined_pull (i : L) :
    (joined z).pull.comap (Prod.sectL I i) = (z i).pull := by
  have hi : ∀ {a b c : I} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
      joinedTriangle z i i p = ⟨_, (z i).change p⟩ := by
    intros
    rw [joinedTriangle, dite_eq_left rfl]
  let T := ∀ {a b c : I} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h),
    Σ m : Pairing ((x i).obj f) ((x i).obj g) ((x i).obj h),
      Square m (y.comp p) ((z i).J f) ((z i).J g) ((z i).J h)
  let P (s : T) : (D).Diagram I :=
    let F : DiagramFrame S I := ⟨(x i).obj,fun p => (s p).1⟩
    let t : Comparison F y := ⟨(z i).J,fun p => (s p).2⟩
    t.pull
  exact congrArg P (show (fun {_ _ _ _ _ _} p => joinedTriangle z i i p) =
      (fun {_ _ _ _ _ _} p => ⟨_, (z i).change p⟩ : T) from by
    funext a b c f g h p
    exact hi p)

end Comparison
end CatLib.BrauerPicard
