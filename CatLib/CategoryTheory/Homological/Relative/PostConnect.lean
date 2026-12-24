/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:44:49 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.LiftClass
public import CatLib.CategoryTheory.Homological.Relative.CompareExtension
public import CatLib.CategoryTheory.Homological.Bar.Bilinear

/-! # The connecting map in the target variable

Postcomposition with an allowable one-extension is computed by lifting
a representative and factoring its differential through the kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {X Y Z : C} {i : X ⟶ Y} {q : Y ⟶ Z}

namespace AllowableExact
open Augmented
open Bar
variable {L : D ⥤ C} (a : L ⊣ U) [Preadditive D] [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (h : AllowableExact U i q) (k : Type*) [CommRing k] [Linear k C]
  {P : Augmented C} (r : P.Resolves U) (n : ℕ)
local notation "H" => fun N n => HomologicalComplex.homology (P.complex k N) n
local notation "R" => augmented (Adjunction.counit a)
local notation "res" => resolution a

/-- Splice the allowable extension onto a class with target `Z`. -/
def postConnect : H Z n →ₗ[k] H X (n+1) :=
  (yonedaLinear k r (res Z) X n 1).flip (h.extensionClass a k)

omit [Preadditive D] [U.Additive] [U.Faithful] [U.PreservesMonomorphisms]
  [U.PreservesEpimorphisms] in
include h in
/-- Independence of the lift as an explicit boundary. -/
theorem class_lift_eq (b c : P.obj (n+1) ⟶ Y) (e : b ≫ q = c ≫ q)
    (f g : P.cocycles k X (n+1)) (hf : f.val ≫ i = P.d (n+1) ≫ b)
    (hg : g.val ≫ i = P.d (n+1) ≫ c) :
    P.classOf k X (n+1) f = P.classOf k X (n+1) g := by
  let := h.mono
  rw [classOf_eq, boundary_succ]
  exact ⟨h.lift (b-c) (by rw [Preadditive.sub_comp, e, sub_self]), by
    rw [← cancel_mono i, assoc, lift_i, Preadditive.comp_sub, Preadditive.sub_comp, hf, hg]⟩

theorem postConnect_class (t : P.cocycles k Z n) (b : P.obj (n+1) ⟶ Y)
    (hb : b ≫ q = t.val) (f : P.cocycles k X (n+1)) (hf : f.val ≫ i = P.d (n+1) ≫ b) :
    h.postConnect a k r n (P.classOf k Z n t) = P.classOf k X (n+1) f := by
  let l := r.lifting (res Z) n t.val t.property
  change yoneda k r (res Z) _ ((R Z).classOf k X 1 (h.extensionCycle a k)) = _
  erw [yoneda_classOf k r (res Z) t (h.extensionCycle a k) l]
  refine h.class_lift_eq k n (l.map 0 ≫ h.sectionMap a) b ?_ _ f ?_ hf
  · rw [assoc, h.sectionMap_q, hb]
    exact l.start
  · change (l.map 1 ≫ h.extensionMap a) ≫ i = _
    rw [assoc, h.extensionMap_i, ← assoc (P.d (n+1)), l.step 0, assoc]
    rfl

theorem postConnect_apply (x : H Z n) :
    h.postConnect a k r n x = yoneda k r (res Z) x (h.extensionClass a k) := rfl

end AllowableExact

end CatLib
