/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:17:03 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.CofreeColimits
public import CatLib.CategoryTheory.Abelian.Endomorphisms.Evaluation
public import Mathlib.CategoryTheory.Generator.Basic

/-! # A projection that need not extend

When `P` separates and `T(P)` is nonzero but has no nonzero maps
back to `P`, projection onto `P` centralizes the endomorphisms of the
cofree arrow. Naturality with maps into the zero arrow rules it out.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
namespace Gluing
open CommaExact
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] (T : C ⥤ C) [T.Additive]
local notation "A" => Comma (𝟭 C) T

local notation "H" => Comma.fst (𝟭 C) T
local notation "E" => CategoryTheory.Functor.obj (cofree T)
variable (P : C)

/-- The projection onto the first summand, as an endomorphism. -/
def projection : (H).obj (E P) ⟶ (H).obj (E P) :=
  biprod.fst ≫ biprod.inl

omit [T.Additive] in
theorem projection_commutes (noDual : ∀ g : T.obj P ⟶ P, g = 0) (f : E P ⟶ E P) :
    (H).map f ≫ projection T P = projection T P ≫ (H).map f := by
  let m : P ⊞ T.obj P ⟶ P ⊞ T.obj P := f.left
  have e : m ≫ biprod.snd = biprod.snd ≫ T.map f.right := f.w
  have z : biprod.inr ≫ m ≫ biprod.fst = 0 := noDual _
  change m ≫ biprod.fst ≫ biprod.inl = (biprod.fst ≫ biprod.inl) ≫ m
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp [z, e]
  rw [← assoc, biprod.inl_snd, zero_comp]

/-- The arrow `T(P) ⟶ T(0)`. -/
def target : A := ⟨T.obj P, 0, 0⟩

def test (x : P ⊞ T.obj P ⟶ T.obj P) : E P ⟶ target T P :=
  ⟨x, 0, by simp [target]⟩

theorem projection_no_extension (sep : IsSeparator P)
    (nz : 𝟙 (T.obj P) ≠ 0) (s : (H) ⟶ (H)) : s.app (E P) ≠ projection T P := by
  intro h
  let a : T.obj P ⟶ T.obj P := s.app (target T P)
  have e (x : P ⊞ T.obj P ⟶ T.obj P) :
      x ≫ a = (biprod.fst ≫ biprod.inl) ≫ x := by
    have b := s.naturality (test T P x)
    rw [h] at b
    exact b
  have z : a = 0 := by
    have b := (biprod.inr : T.obj P ⟶ P ⊞ T.obj P) ≫= e biprod.snd
    simpa using b
  have q : 𝟙 (T.obj P) = 0 := by
    apply sep.def
    intro x
    have b := (biprod.inl : P ⟶ P ⊞ T.obj P) ≫= e (biprod.fst ≫ x)
    simpa [z] using b.symm
  exact nz q

variable (k : Type*) [CommRing k] [Linear k C]

theorem evaluation_not_surjective (sep : IsSeparator P) (nz : 𝟙 (T.obj P) ≠ 0)
    (noDual : ∀ g : T.obj P ⟶ P, g = 0) :
    ¬ Function.Surjective (evaluation k (H) (E P)) := by
  intro surj
  let x : commutant k (H) (E P) :=
    ⟨End.of (projection T P), (mem_commutant k _ _ _).mpr (projection_commutes T P noDual)⟩
  obtain ⟨s, hs⟩ := surj x
  exact projection_no_extension T P sep nz s.asHom (congrArg (fun a => a.val.asHom) hs)

end Gluing

end CatLib.Endomorphisms
