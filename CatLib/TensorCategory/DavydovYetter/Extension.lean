/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:39:28 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.LongExact
public import CatLib.CategoryTheory.Homological.Relative.SectionCycle
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The Davydov–Yetter cocycle of an allowable extension

For any underlying section, its failure to intertwine the two
half-braidings lands in the kernel. This gives an explicit representative
of the class used in FGS Corollary 4.17.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) {A B E : RelativeCenter F} (N : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "L" => CatLib.Bar.resolution (HopfDouble.Relative.adjunction p)
local notation "T" => CatLib.Bar.power (Comonad.toFunctor (comonad p))
local notation "pc" => CatLib.Bar.precompClass (Comonad.ε (comonad p)) k N
local notation "e" => fun X n => cohomologyEquiv k p X N n
variable {i : A ⟶ B} {q : B ⟶ E} (h : AllowableExact (RelativeCenter.forget F) i q)
variable (s : E.1 ⟶ B.1) (hs : s ≫ q.f = 𝟙 E.1)

/-- The DY class of the short exact sequence. -/
def extensionClass : H E A 1 :=
  cohomologyEquiv k p E A 1 (h.extensionClass p.adjunction k)

/-- A representative computed using a chosen splitting in the target. -/
def extensionCycle : cycles k p E A 1 :=
  cyclesEquiv k p E A 1 (h.sectionCycle p.adjunction k s hs)

/-- Every splitting gives the same class. -/
theorem classOf_extensionCycle :
    classOf k p E A 1 (extensionCycle k p h s hs) = extensionClass k p h := by
  rw [extensionCycle, extensionClass, ← cohomologyEquiv_classOf]
  exact congrArg _ (h.sectionCycle_class p.adjunction k s hs)

omit [Abelian D] [MonoidalPreadditive D] in
theorem section_read :
    read p 0 E B (AllowableExact.sectionLift p.adjunction s) =
      fun _ => s ≫ (λ_ B.1).inv := by
  funext w
  rw [read_zero, ← assoc]
  have hx : p.unit E.1 ≫ (AllowableExact.sectionLift p.adjunction s).f = s :=
    (p.adjunction.homEquiv E.1 B).apply_symm_apply s
  rw [hx]

/-- Postcomposing with the kernel inclusion yields the coboundary of the section. -/
theorem extensionCycle_post :
    post i.f (extensionCycle k p h s hs).val.val =
      differential E B (fun _ : Word C 0 => s ≫ (λ_ B.1).inv) := by
  rw [extensionCycle, cyclesEquiv_apply, ← read_post]
  change read p 1 E B (h.sectionFactor p.adjunction s hs ≫ i) = _
  rw [h.sectionFactor_i]
  erw [read_d p 0 E B, section_read]

/-- In ordinary one-input coordinates, with the initial unitor removed. -/
theorem extensionCycle_apply (X : C) :
    (extensionCycle k p h s hs).val.val (X, PUnit.unit) ≫
      (λ_ (F.obj X)).hom ▷ A.1 ≫ F.obj X ◁ i.f =
      (E.2.β X).hom ≫ F.obj X ◁ s - s ▷ F.obj X ≫ (B.2.β X).hom := by
  have eq := congrFun (extensionCycle_post k p h s hs) (X, PUnit.unit)
  change (extensionCycle k p h s hs).val.val (X, PUnit.unit) ≫
    ((𝟙_ D) ⊗ F.obj X) ◁ i.f = _ at eq
  erw [← whisker_exchange, ← assoc, eq]
  simp only [differential, remaining, prepend, product]
  erw [Preadditive.sub_comp]
  apply congrArg₂ Sub.sub <;> monoidal

end CatLib.DavydovYetter.Bar
