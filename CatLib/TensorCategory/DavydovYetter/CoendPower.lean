/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:43:40 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Dinatural
public import CatLib.TensorCategory.DavydovYetter.CoefficientMaps
public import CatLib.CategoryTheory.Homological.Bar.Reduction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The iterated centralizer on an arbitrary object

Each word represents a coend in GHS (3.14)–(3.17). At the first input,
the innermost occurrence of the monad becomes the new parameter.
This construction also covers objects without a half-braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
namespace Inputs

variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{w} D] [MonoidalCategory D]
  {F : C ⥤ D} {n : ℕ} {P P' R R' Q : D}
variable [MonoidalCategory C] [F.Monoidal] [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F)
local notation "T" => Adjunction.toMonad (HopfDouble.Relative.adjunction p)
local notation "Z" => CatLib.MonadBar.term (T)
local notation "a₀" => HopfDouble.Relative.adjunction p
local notation "G" => Comonad.toFunctor (comonad p)
local notation "U" => RelativeCenter.forget F

/-- Expose the innermost monad while using the usual outer recursion
for monad powers. -/
def inside (P : D) : (n : ℕ) → Z ((T).obj P) n ≅ Z P (n+1)
  | 0 => Iso.refl _
  | n+1 => (T).mapIso (inside P n)

variable (n : ℕ) (P : D)

/-- Successive universal maps in ordinary natural coordinates. -/
def evaluate : (n : ℕ) → (P : D) → (Z P n ⟶ Q) → Family F n P (𝟙_ D) Q
  | 0, _, f => fun _ => f ≫ (λ_ Q).inv
  | n+1, P, f => expandOne p P (evaluate n ((p P).obj) ((inside p P n).hom ≫ f))

theorem evaluate_post (f : Z P n ⟶ Q) {Q' : D} (g : Q ⟶ Q') :
    evaluate p n P (f ≫ g) = post g (evaluate p n P f) := by
  induction n generalizing P with
  | zero =>
    funext x
    change (f ≫ g) ≫ (λ_ Q').inv = (f ≫ (λ_ Q).inv) ≫ (𝟙_ D) ◁ g
    rw [assoc, leftUnitor_inv_naturality, assoc]
  | succ n ih =>
    rw [evaluate, evaluate, ← assoc, ih]
    funext w
    exact congrFun (prepend_post ((p P).part.app w.1) ((moveUnit F).hom.app w.1) g _) w.2

theorem evaluate_natural (f : Z P n ⟶ Q) : Natural (evaluate p n P f) := by
  induction n generalizing P with
  | zero => trivial
  | succ n ih =>
    rw [evaluate, expandOne_natural_iff]
    exact ih _ _

theorem evaluate_injective : Function.Injective (evaluate p n P (Q := Q)) := by
  induction n generalizing P with
  | zero =>
    intro f g h
    exact (cancel_mono (λ_ Q).inv).mp (congrFun h PUnit.unit)
  | succ n ih =>
    intro f g h
    rw [evaluate, evaluate] at h
    exact (cancel_epi _).mp (ih _ (expandOne_injective p P h))

theorem evaluate_surjective {t : Family F n P (𝟙_ D) Q} (h : Natural t) :
    ∃ f, evaluate p n P f = t := by
  induction n generalizing P with
  | zero =>
    refine ⟨t PUnit.unit ≫ (λ_ Q).hom, ?_⟩
    funext w
    cases w
    change (t PUnit.unit ≫ (λ_ Q).hom) ≫ (λ_ Q).inv = _
    erw [assoc, Iso.hom_inv_id, comp_id]
  | succ n ih =>
    obtain ⟨s, hs, rfl⟩ := expandOne_surjective p h
    obtain ⟨f, rfl⟩ := ih _ hs
    exact ⟨(inside p P n).inv ≫ f, by rw [evaluate, Iso.hom_inv_id_assoc]⟩

/-- Universal family in mate coordinates. -/
def universal :
    HopfDouble.Universal (functor F n P) (functor F n (𝟙_ D)) where
  obj := Z P n
  part := {
    app x := evaluate p n P (𝟙 _) x.letters
    naturality _ _ f := (natural_iff _).mp (evaluate_natural p n P (𝟙 _)) f }
  bij Q := by
    have e (g : Z P n ⟶ Q) : post g (evaluate p n P (𝟙 _)) = evaluate p n P g := by
      rw [← evaluate_post, id_comp]
    constructor
    · intro f g h
      apply evaluate_injective p n P
      rw [← e f, ← e g]
      funext w
      exact congrArg (fun t : HopfDouble.Family (functor F n P) (functor F n (𝟙_ D)) Q =>
        t.app ⟨w⟩) h
    · intro t
      have ht : Natural (F := F) (P := P) (R := 𝟙_ D) (Q := Q)
          (fun w : Word C n => t.app ⟨w⟩) :=
        (natural_iff _).mpr fun {x y} f => t.naturality (X := ⟨x⟩) (Y := ⟨y⟩) f
      obtain ⟨g, hg⟩ := evaluate_surjective p n P ht
      refine ⟨g, NatTrans.ext ?_⟩
      funext x
      exact congrFun ((e g).trans hg) x.letters

/-- The universal components, indexed by the actual tuples in (3.32). -/
def inclusion : Diagonal F n P (𝟙_ D) (Z P n) :=
  bend (evaluate p n P (𝟙 _))

theorem inclusion_dinatural : Dinatural (inclusion p n P) :=
  (dinatural_iff _).mpr (evaluate_natural p n P (𝟙 _))

/-- The single coend over the product category with vertex `Zⁿ P`. -/
def isColimit : IsColimit (cowedge (inclusion p n P) (inclusion_dinatural p n P)) :=
  (universal p n P).isColimit

theorem inclusion_comp (f : Z P n ⟶ Q) (x : Word C n) :
    inclusion p n P x ≫ f = bend (evaluate p n P f) x := by
  have e := (universal p n P).part.post_coeff f ⟨x⟩
  rw [← show post f (evaluate p n P (𝟙 _)) = evaluate p n P f from by
    rw [← evaluate_post, id_comp]]
  exact e.symm

end Inputs
end CatLib.DavydovYetter.Bar
