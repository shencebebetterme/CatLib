/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:56:31 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Generator

/-! # Reconstructing a monoidal functor from its values on three powers

The endomorphisms and the maps from one copy to two recover the tensorator
and its associativity. Compatibility with the crossing gives the braided
version as a separate final step.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category Limits SumGenerators
open ChannelComparison.Labels
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- Compatibility with endomorphisms and with maps from one to two copies.
The third power uses left association. -/
structure TensorTriple (F : C ⥤ D) (X : C) (Y : D) where
  one : F.obj X ≅ Y
  two : F.obj (X ⊗ X) ≅ Y ⊗ Y
  three : F.obj ((X ⊗ X) ⊗ X) ≅ (Y ⊗ Y) ⊗ Y
  ends : ∀ f : X ⟶ X, ∃ g : Y ⟶ Y, F.map f ≫ one.hom = one.hom ≫ g ∧
    F.map (f ▷ X) ≫ two.hom = two.hom ≫ g ▷ Y ∧
    F.map (X ◁ f) ≫ two.hom = two.hom ≫ Y ◁ g
  maps : ∀ f : X ⟶ X ⊗ X, ∃ g : Y ⟶ Y ⊗ Y, F.map f ≫ two.hom = one.hom ≫ g ∧
    F.map (f ▷ X) ≫ three.hom = two.hom ≫ g ▷ Y ∧
    F.map (X ◁ f ≫ (α_ X X X).inv) ≫ three.hom =
      two.hom ≫ Y ◁ g ≫ (α_ Y Y Y).inv

variable [BraidedCategory C] [BraidedCategory D]

/-- A tensor comparison that also matches the crossing on two copies. -/
structure Triple (F : C ⥤ D) (X : C) (Y : D) extends TensorTriple F X Y where
  beta : F.map (β_ X X).hom ≫ two.hom = two.hom ≫ (β_ Y Y).hom

end
variable {k : Type} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category.{0} C] [FusionCategory k C]
    [Category.{0} D] [FusionCategory k D] {F : C ⥤ D} [F.Additive] {X : C} {Y : D}

namespace TensorTriple
variable (s : TensorTriple F X Y)
local notation "a" => s.one.hom
local notation "b" => s.two.hom
local notation "c" => s.three.hom

omit [IsAlgClosed k] in
theorem extend (h : Covers X) :
    ∃ u : curriedTensorPre F ≅ curriedTensorPost F,
      (u.hom.app X).app X ≫ b = a ⊗ₘ a := by
  let v := (s.one ⊗ᵢ s.one) ≪≫ s.two.symm
  have eq : v.hom ≫ b = a ⊗ₘ a := by simp [v]
  obtain ⟨u,w⟩ := h.tensorator (F:=F) v (by
    intro f
    obtain ⟨g,l,mid,_⟩ := s.ends f
    apply (cancel_mono b).mp
    rw [assoc,assoc,eq,mid,← assoc,eq,← tensorHom_id,← tensorHom_id,
      tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,id_comp,comp_id,l]) (by
    intro f
    obtain ⟨g,l,_,mid⟩ := s.ends f
    apply (cancel_mono b).mp
    rw [assoc,assoc,eq,mid,← assoc,eq,← id_tensorHom,← id_tensorHom,
      tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,id_comp,comp_id,l])
  exact ⟨u,w ▸ eq⟩

variable (u : curriedTensorPre F ≅ curriedTensorPost F)
local notation "m" => fun A B => Iso.app (Iso.app u A) B
variable (v : (u.hom.app X).app X ≫ s.two.hom = s.one.hom ⊗ₘ s.one.hom)
include v

omit [IsAlgClosed k] in
theorem left (h : Covers X) :
    (m (X ⊗ X) X).hom ≫ c = b ⊗ₘ a := by
  apply h.test (F ⋙ tensorRight (F.obj X))
  intro f
  obtain ⟨g,t,w,_⟩ := s.maps f
  change F.map f ▷ _ ≫ _ = F.map f ▷ _ ≫ _
  rw [TensorComparison.natL_assoc, w,← assoc]
  change ((u.hom.app X).app X ≫ b) ≫ _ = _
  rw [v,← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
    id_comp,comp_id,t]

omit [IsAlgClosed k] in
theorem right (h : Covers X) :
    (m X (X ⊗ X)).hom ≫ F.map (α_ X X X).inv ≫ c = (a ⊗ₘ b) ≫ (α_ Y Y Y).inv := by
  apply h.test (F ⋙ tensorLeft (F.obj X))
  intro f
  obtain ⟨g,t,_,w⟩ := s.maps f
  change F.obj X ◁ F.map f ≫ _ = F.obj X ◁ F.map f ≫ _
  rw [TensorComparison.natR_assoc,← F.map_comp_assoc,w,← assoc]
  change ((u.hom.app X).app X ≫ b) ≫ _ = _
  rw [v,← id_tensorHom,← id_tensorHom,tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc,
    id_comp,comp_id,t]

omit [IsAlgClosed k] in
theorem associativity (h : Covers X) :
    (m X X).hom ▷ F.obj X ≫ (m (X ⊗ X) X).hom ≫ F.map (α_ X X X).hom =
      (α_ _ _ _).hom ≫ F.obj X ◁ (m X X).hom ≫ (m X (X ⊗ X)).hom := by
  apply (cancel_mono (F.map (α_ X X X).inv)).mp
  apply (cancel_mono c).mp
  have vv : (m X X).hom ≫ b = a ⊗ₘ a := v
  simp only [assoc,← F.map_comp_assoc,Iso.hom_inv_id,F.map_id,id_comp]
  rw [s.left u v h,s.right u v h,← tensorHom_id,← id_tensorHom,tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom_assoc,id_comp,vv,← assoc,← associator_naturality,assoc,Iso.hom_inv_id,comp_id]

/-- A tensorator with the recovered component on the generating pair
already satisfies associativity. -/
def core [F.Linear k] (h : Covers X) (e : 𝟙_ D ≅ F.obj (𝟙_ C)) : F.CoreMonoidal :=
  coreMonoidalOfAssociativity F e (fun A B => (u.app A).app B)
    (TensorComparison.natural F u) (h.association u (h.triple u (s.associativity u v h)))

omit v [IsAlgClosed k] in
include s in
theorem monoidal [F.Linear k] (h : Covers X) (e : 𝟙_ D ≅ F.obj (𝟙_ C)) :
    Nonempty F.Monoidal := by
  obtain ⟨u,w⟩ := s.extend h
  exact ⟨(s.core u w h e).toMonoidal⟩

end TensorTriple

variable [BraidedCategory C] [BraidedCategory D]
open BraidedCategory
namespace Triple
variable (s : Triple F X Y)
local notation "a" => s.one.hom
local notation "b" => s.two.hom
local notation "c" => s.three.hom

omit [IsAlgClosed k] in
theorem extend (h : Covers X) :
    ∃ u : curriedTensorPre F ≅ curriedTensorPost F,
      (u.hom.app X).app X ≫ b = a ⊗ₘ a :=
  s.toTensorTriple.extend h

variable (u : curriedTensorPre F ≅ curriedTensorPost F)
local notation "m" => fun A B => Iso.app (Iso.app u A) B
variable (v : (u.hom.app X).app X ≫ s.two.hom = s.one.hom ⊗ₘ s.one.hom)
include v

omit [IsAlgClosed k] in
theorem left (h : Covers X) :
    (m (X ⊗ X) X).hom ≫ c = b ⊗ₘ a :=
  s.toTensorTriple.left u v h

omit [IsAlgClosed k] in
theorem right (h : Covers X) :
    (m X (X ⊗ X)).hom ≫ F.map (α_ X X X).inv ≫ c = (a ⊗ₘ b) ≫ (α_ Y Y Y).inv :=
  s.toTensorTriple.right u v h

omit [IsAlgClosed k] in
theorem associativity (h : Covers X) :
    (m X X).hom ▷ F.obj X ≫ (m (X ⊗ X) X).hom ≫ F.map (α_ X X X).hom =
      (α_ _ _ _).hom ≫ F.obj X ◁ (m X X).hom ≫ (m X (X ⊗ X)).hom :=
  s.toTensorTriple.associativity u v h

omit [IsAlgClosed k] [F.Additive] in
theorem crossing :
    (m X X).hom ≫ F.map (β_ X X).hom = (β_ _ _).hom ≫ (m X X).hom := by
  apply (cancel_mono b).mp
  have vv : (m X X).hom ≫ b = a ⊗ₘ a := v
  rw [assoc,assoc,s.beta,← assoc,vv,braiding_naturality]

omit v [IsAlgClosed k] in
include s in
theorem braided [F.Linear k] (h : Covers X) (e : 𝟙_ D ≅ F.obj (𝟙_ C)) : Nonempty F.Braided := by
  obtain ⟨u,w⟩ := s.extend h
  let z := s.toTensorTriple.core u w h e
  exact ⟨{ z.toMonoidal with braided := h.crossing u (s.crossing u w) }⟩

end Triple
end CatLib.TensorLink
