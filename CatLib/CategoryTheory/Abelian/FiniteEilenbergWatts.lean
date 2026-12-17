/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:54:16 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.RegularGenerator

/-! # Eilenberg–Watts for finite modules (EGNO 1.8.8–10)

The tensor product over a possibly noncommutative algebra A is specified by
the usual balanced universal property. The coefficient V is a left B-module
with a commuting right A-action. For a right exact functor F the canonical
choice is V = F(A), with the right action obtained from right multiplication.
-/

@[expose] public section
noncomputable section

namespace CatLib.FiniteEilenbergWatts
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
universe u v

variable {A : Type u} {B : Type v} [Ring A] [Ring B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    {F : FGModuleCat.{u} A ⥤ FGModuleCat.{v} B}

/-- A functorial balanced tensor product over A with a fixed coefficient module. -/
abbrev Presentation (F : FGModuleCat.{u} A ⥤ FGModuleCat.{v} B) :=
  TensorPresentation (regular A) F

variable (T : Presentation F)

/-- The coefficient carries a right action of A by B-linear endomorphisms. -/
def rightAction : Aᵐᵒᵖ →+* End T.V := T.action.comp (regularEnd A).toRingHom

/-- The pure tensor map, curried in the module variable. -/
def pureTensor (X : FGModuleCat A) : X →+ (T.V ⟶ F.obj X) :=
  (T.pair X).comp (element X).toAddMonoidHom

/-- Moving a scalar across the tensor sign uses the right action on V. -/
theorem balance (X : FGModuleCat A) (x : X) (a : A) :
    pureTensor T X (a • x) = (rightAction T (.op a)).asHom ≫ pureTensor T X x := by
  change T.pair X (element X (a • x)) = _
  rw [← regularEnd_comp, T.balance]
  rfl

/-- Naturality of pure tensors gives the functorial action on all morphisms. -/
theorem naturality {X Z : FGModuleCat A} (x : X) (f : X ⟶ Z) :
    pureTensor T X x ≫ F.map f = pureTensor T Z (f.hom.hom x) := by
  change T.pair X (element X x) ≫ F.map f = _
  rw [← T.naturality, element_comp]
  rfl

/-- Every additive A-balanced family of B-linear maps factors uniquely
through the pure tensor map. This characterizes V ⊗[A] X as a B-module. -/
theorem universal {X : FGModuleCat A} {Y : FGModuleCat B} (b : X →+ (T.V ⟶ Y))
    (hb : ∀ (a : A) (x : X), b (a • x) = (rightAction T (.op a)).asHom ≫ b x) :
    ∃! g : F.obj X ⟶ Y, ∀ x, pureTensor T X x ≫ g = b x := by
  let c := b.comp (element X).symm.toAddMonoidHom
  have val (x : X) : c (element X x) = b x := by simp [c]
  have h (a : regular A ⟶ regular A) (u : regular A ⟶ X) :
      c (a ≫ u) = (T.action (.of a)).asHom ≫ c u := by
    obtain ⟨r, hr⟩ := (regularEnd A).surjective (End.of a)
    obtain ⟨x, rfl⟩ := (element X).surjective u
    have eq : a = (regularEnd A r).asHom := congrArg End.asHom hr.symm
    have comp : (regularEnd A r).asHom ≫ element X x = element X (r.unop • x) :=
      regularEnd_comp X x r.unop
    rw [eq, comp, val, val]
    exact hb r.unop x
  obtain ⟨g, hg, uniq⟩ := T.universal c h
  refine ⟨g, fun x => (hg (element X x)).trans (val x), fun f hf => uniq f ?_⟩
  intro u
  obtain ⟨x, rfl⟩ := (element X).surjective u
  exact (hf x).trans (val x).symm

variable (F) [F.Additive]

/-- The coefficient of the canonical presentation is definitionally F(A). -/
def canonical [PreservesFiniteColimits F] : Presentation F :=
  have := regular_projective A
  TensorPresentation.ofRightExact (regular A) F (regular_generates A)

@[simp] theorem canonical_pureTensor [PreservesFiniteColimits F] (X : FGModuleCat A) (x : X) :
    pureTensor (canonical F) X x = F.map (element X x) := rfl

/-- The ring version holds for arbitrary left Noetherian rings. -/
theorem presentation_iff : Nonempty (Presentation F) ↔ PreservesFiniteColimits F :=
  have := regular_projective A
  TensorPresentation.nonempty_iff (regular_generates A)

section Scalars

variable (k : Type*) [Field k] [Algebra k A] [Algebra k B]

/-- Multiplication by a central scalar, even when the acting algebra is noncommutative. -/
def scalar {R : Type*} [Ring R] [Algebra k R] (X : FGModuleCat R) (t : k) : X ⟶ X :=
  FGModuleCat.ofHom {
    toFun := fun x => algebraMap k R t • x
    map_add' := smul_add _
    map_smul' := fun r x => by
      change algebraMap k R t • r • x = r • algebraMap k R t • x
      rw [← mul_smul, ← mul_smul, Algebra.commutes] }

/-- Equality of the two field actions makes the coefficient a (B,A)-bimodule over k. -/
def TensorRepresentable : Prop :=
  ∃ T : Presentation F, ∀ t : k,
    (rightAction T (.op (algebraMap k A t))).asHom = scalar k T.V t

/-- EGNO 1.8.10. Linearity is needed only on scalar multiples of the identity
of the regular module. This formulation also applies to noncommutative algebras. -/
theorem tensorRepresentable_iff
    (linear : ∀ t : k, F.map (scalar k (regular A) t) = scalar k (F.obj (regular A)) t) :
    TensorRepresentable F k ↔ PreservesFiniteColimits F := by
  refine ⟨fun ⟨t, _⟩ => (presentation_iff F).mp ⟨t⟩, fun h => ⟨canonical F, ?_⟩⟩
  intro t
  have eq : (regularEnd A (.op (algebraMap k A t))).asHom = scalar k (regular A) t := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (Algebra.commutes (R := k) (A := A) t a).symm
  change F.map (regularEnd A (.op (algebraMap k A t))).asHom = scalar k (F.obj (regular A)) t
  rw [eq, linear]

end Scalars
end CatLib.FiniteEilenbergWatts
