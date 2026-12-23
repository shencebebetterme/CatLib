/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:18:24 +08:00
-/
module

public import Mathlib.Algebra.Group.Shrink
public import CatLib.TensorCategory.ExactSequence.Centrality.Descent

/-! # Recognition by a torsor for the induced algebra -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

open scoped CentralMonObj
open GaloisAlgebra
universe v
namespace TensorFunctor
section
variable (k : Type*) [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {R : D ⥤ C} (b : F ⊣ R)
local notation "B" => inducedUnitAlgebra b
local notation "A" => Mon.X (B)
local notation "M" => RightModules (A)
local notation "K" => modules b
open RelativeCenter
variable {G : Type} [Group G] {L : D ⥤ C} (a : L ⊣ F)

omit [F.Additive] [IsTensorFunctor k F] in
theorem action_central (c : Central k b) (t : G →* End (B)) : IsCentralAction (B) t := by
  obtain ⟨_,_,s,h,_⟩ := c
  constructor
  intro g X
  obtain ⟨f,e⟩ := h _ _ s s (actHom (B) t g)
  rw [← e]
  exact f.comm X

/-- A finite group acting on the induced central algebra, the evaluation
at its orbit, and descent by the associated tensor action. -/
def Realized [Finite G] : Prop :=
  ∃ (t : G →* End (B)) (c : IsCentralAction (B) t),
    letI := c
    IsIso (biproduct.lift (fun g => F.map (actHom (B) t g) ≫ b.counit.app (𝟙_ D)) :
      F.obj (A) ⟶ ⨁ fun _ : G => 𝟙_ D) ∧
    IsIso (canonicalMap (B) t) ∧ Descent k b t

theorem realized_of_orbit [Finite G]
    (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) (c : Central k b)
    (r : KernelOrbit k F G) : Realized k b (G := G) := by
  let := action_central k b c (r.action b n)
  exact ⟨r.action b n,inferInstance,r.evaluations_iso b n,r.galois b n,
    descent_of_galois k b _ d⟩

end

variable (k : Type*) [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {R : D ⥤ C} (b : F ⊣ R)
local notation "B" => inducedUnitAlgebra b
local notation "A" => Mon.X (B)
local notation "M" => RightModules (A)
local notation "K" => modules b
open RelativeCenter
variable {G : Type} [Group G] {L : D ⥤ C} (a : L ⊣ F)


include a in
theorem central_of_realized [Finite G] (n : IsNormalTensorFunctor F)
    (h : Realized k b (G := G)) : Central k b := by
  obtain ⟨t,c,ev,_⟩ := h
  apply (central_iff k a b n).mpr
  apply (normal_push_iff k a b).mpr
  let Z := rightObj b (𝟙_ (RelativeCenter F))
  let f (g : G) : Z ⟶ Z := ⟨actHom (B) t g, c.central g⟩
  let W := fun _ : G => 𝟙_ (RelativeCenter F)
  let j : (push F).obj Z ⟶ ⨁ W :=
    biproduct.lift fun g => (rightEquiv b _ Z).symm (f g)
  have hj : IsIso ((forget F).map j) := by
    apply (isIso_comp_right_iff _ ((forget F).mapBiproduct W).hom).mp
    have e : (forget F).map j ≫ ((forget F).mapBiproduct W).hom =
        (biproduct.lift (fun g => F.map (actHom (B) t g) ≫ b.counit.app (𝟙_ D)) :
          F.obj (A) ⟶ ⨁ fun _ : G => 𝟙_ D) := by
      apply biproduct.hom_ext
      intro g
      unfold j
      erw [assoc,Functor.mapBiproduct_hom,biproduct.lift_π,← Functor.map_comp,
        biproduct.lift_π,biproduct.lift_π]
      rfl
    rw [e]
    exact ev
  let := isIso_of_reflects_iso j (forget F)
  exact (IsSumOfTensorUnits.sum (V := W) fun _ => IsSumOfTensorUnits.unit).iso (asIso j).symm

variable [IsAlgClosed k] [CharZero k]

include a in
/-- Centrality recognizes finite group equivariantizations, with an
explicit Galois action on the induced algebra. -/
theorem recognition (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) :
    Central k b ↔ ∃ (H : Type) (_ : Group H) (_ : Fintype H), Realized k b (G := H) := by
  classical
  constructor
  · intro c
    obtain ⟨G,gr,fin,⟨r⟩⟩ := KernelOrbit.exists_of_normal k a n d ((central_iff k a b n).mp c)
    let := Fintype.ofFinite G
    let := Fintype.ofEquiv G (equivShrink.{0} G)
    exact ⟨Shrink.{0} G,inferInstance,inferInstance,realized_of_orbit k b n d c
      (r.reindex Shrink.mulEquiv.symm)⟩
  · rintro ⟨H,gr,fin,h⟩
    exact central_of_realized k b a n h

end TensorFunctor
end CatLib
