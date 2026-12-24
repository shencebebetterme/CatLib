/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:41:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SaavedraUnit
public import Mathlib.CategoryTheory.HomCongr

/-! # Comparing unit morphisms

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
1.7 and 2.16–2.20. A single component of one compatibility implies all the
others. Tensor cancellation is defined by the two bijections of hom sets.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {A : TensorReassociation C} {I J : C}

local infixr:70 " ⊗ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

/-- Factor the bifunctor's map through the first variable. -/
theorem map_right_left {X Y : C} (f : I ⟶ J) (g : X ⟶ Y) :
    A.map f g = f ▷ X ≫ J ◁ g := by
  unfold left right
  rw [A.map_comp, Category.comp_id, Category.id_comp]

/-- Factor the bifunctor's map through the second variable. -/
theorem map_left_right {X Y : C} (f : I ⟶ J) (g : X ⟶ Y) :
    A.map f g = I ◁ g ≫ f ▷ Y :=
  (map_right_left f g).trans (A.exchange f g).symm

variable (A) in
/-- Kock 2.16. Tensoring an arrow with a variable map acts bijectively on hom sets. -/
structure TensorCancellable (f : I ⟶ J) : Prop where
  left (X Y : C) : Function.Bijective fun g : X ⟶ Y => A.map f g
  right (X Y : C) : Function.Bijective fun g : X ⟶ Y => A.map g f

/-- A morphism in Kock's category of Saavedra units. -/
structure Saavedra.Compatible (U : A.Saavedra I) (V : A.Saavedra J) (f : I ⟶ J) : Prop where
  cancel : A.TensorCancellable f
  mul : U.mul.hom ≫ f = A.map f f ≫ V.mul.hom

/-- A morphism in Kock's category of LR units. -/
structure LR.Compatible (U : A.LR I) (V : A.LR J) (f : I ⟶ J) : Prop where
  left (Y : C) : f ▷ Y ≫ V.left.hom.app Y = U.left.hom.app Y
  right (X : C) : X ◁ f ≫ V.right.hom.app X = U.right.hom.app X

variable (U : A.LR I) (V : A.LR J) (f : I ⟶ J)

/-- Tensor cancellation for isomorphisms out of a cancellable object. -/
theorem tensorCancellable_of_isIso (l : (A.tensorLeft I).FullyFaithful)
    (r : (A.tensorRight I).FullyFaithful) (f : I ⟶ J) [IsIso f] :
    A.TensorCancellable f where
  left X Y := by
    let e := (A.tensorRight Y).mapIso (asIso f)
    convert! (l.homEquiv.trans (Iso.homCongr (Iso.refl _) e)).bijective using 1
    funext g
    change A.map f g = 𝟙 _ ≫ I ◁ g ≫ f ▷ Y
    rw [map_left_right, Category.id_comp]
  right X Y := by
    let e := (A.tensorLeft Y).mapIso (asIso f)
    convert! (r.homEquiv.trans (Iso.homCongr (Iso.refl _) e)).bijective using 1
    funext g
    change A.map g f = 𝟙 _ ≫ g ▷ I ≫ Y ◁ f
    rw [map_right_left, Category.id_comp]

theorem Saavedra.tensorCancellable (S : A.Saavedra I) (f : I ⟶ J) [IsIso f] :
    A.TensorCancellable f := tensorCancellable_of_isIso S.left S.right f

include U V in
/-- For actual units the left surjectivity alone forces invertibility.
Factor each of the two unit constraints through a whiskering of `f`. -/
theorem isIso_of_tensor_surjective
    (h : ∀ X Y, Function.Surjective fun g : X ⟶ Y => A.map f g) : IsIso f := by
  obtain ⟨g, hg⟩ := h I (I ⊗ I) (V.left.inv.app _)
  obtain ⟨k, hk⟩ := h (J ⊗ I) I (U.left.hom.app _)
  dsimp only at hg hk
  have hr : f ▷ I ≫ (J ◁ g ≫ V.left.hom.app _) = 𝟙 _ := by
    rw [← Category.assoc, ← map_right_left, hg]
    exact (V.left.app _).inv_hom_id
  have hl : (U.left.inv.app _ ≫ I ◁ k) ≫ f ▷ I = 𝟙 (J ⊗ I) := by
    rw [Category.assoc, ← map_left_right, hk]
    exact (U.left.app _).inv_hom_id
  have eq : J ◁ g ≫ V.left.hom.app _ = U.left.inv.app _ ≫ I ◁ k := by
    rw [← Category.id_comp (J ◁ g ≫ _), ← hl, Category.assoc, hr, Category.comp_id]
  rw [eq] at hr
  have : IsIso ((A.tensorRight I).map f) := ⟨⟨_, hr, hl⟩⟩
  exact U.toSaavedra.right.isIso_of_isIso_map f

include U V in
theorem tensorCancellable_iff_isIso : A.TensorCancellable f ↔ IsIso f :=
  ⟨fun hf => isIso_of_tensor_surjective U V f fun X Y => (hf.left X Y).2,
   fun _ => U.toSaavedra.tensorCancellable f⟩

/-- Kock 1.7. The canonical comparison between any two LR units. -/
def LR.comparison : I ≅ J := (V.right.app I).symm ≪≫ U.left.app J

/-- Moving an arrow between the two legs of the triangle. -/
theorem LR.mixed_triangle (X Y : C) :
    A.α X I Y ≫ X ◁ (f ▷ Y ≫ V.left.hom.app Y) =
      (X ◁ f ≫ V.right.hom.app X) ▷ Y := by
  rw [A.left_comp, ← A.naturality_middle_assoc, V.triangle, ← A.right_comp]

/-- Testing left compatibility at the target unit suffices for the right constraint. -/
theorem LR.right_of_left (h : f ▷ J ≫ V.left.hom.app J = U.left.hom.app J) (X : C) :
    X ◁ f ≫ V.right.hom.app X = U.right.hom.app X := by
  apply V.toSaavedra.right.map_injective
  change (_ ≫ _) ▷ J = _ ▷ J
  rw [← V.mixed_triangle, h, U.triangle]

variable [A.Coherent]

/-- Testing right compatibility at the source unit suffices for the left constraint. -/
theorem LR.left_of_right (h : I ◁ f ≫ V.right.hom.app I = U.right.hom.app I) (Y : C) :
    f ▷ Y ≫ V.left.hom.app Y = U.left.hom.app Y := by
  apply U.toSaavedra.left.map_injective
  apply (cancel_epi (A.α I I Y)).mp
  change A.α I I Y ≫ I ◁ (_ ≫ _) = A.α I I Y ≫ I ◁ _
  rw [V.mixed_triangle, h, U.triangle]

/-- Kock 2.20. Either family of equations characterizes unit morphisms. -/
theorem LR.left_iff_right :
    (∀ Y, f ▷ Y ≫ V.left.hom.app Y = U.left.hom.app Y) ↔
    (∀ X, X ◁ f ≫ V.right.hom.app X = U.right.hom.app X) :=
  ⟨fun h => U.right_of_left V f (h J), fun h => U.left_of_right V f (h I)⟩


/-- The equation at the target is equivalent to being the canonical comparison. -/
theorem LR.left_iff_eq_comparison :
    f ▷ J ≫ V.left.hom.app J = U.left.hom.app J ↔ f = (U.comparison V).hom := by
  have hn : f ▷ J ≫ V.right.hom.app J = V.right.hom.app I ≫ f :=
    V.right.hom.naturality f
  rw [V.self, hn]
  exact ((V.right.app I).eq_inv_comp).symm

theorem LR.compatible_iff_eq_comparison :
    U.Compatible V f ↔ f = (U.comparison V).hom := by
  rw [← U.left_iff_eq_comparison]
  refine ⟨fun h => h.left J, fun h => ?_⟩
  have hr := U.right_of_left V f h
  exact ⟨(U.left_iff_right V f).2 hr, hr⟩

/-- Kock 1.7 on underlying arrows. -/
theorem LR.existsUnique_compatible : ∃! g : I ⟶ J, U.Compatible V g :=
  ⟨_, (U.compatible_iff_eq_comparison V _).2 rfl,
    fun g hg => (U.compatible_iff_eq_comparison V g).1 hg⟩

/-- Kock 2.19 on hom sets, preserving the underlying map in both directions. -/
theorem LR.compatible_iff_saavedra :
    U.Compatible V f ↔ U.toSaavedra.Compatible V.toSaavedra f := by
  have hn : J ◁ f ≫ V.left.hom.app J = V.left.hom.app I ≫ f :=
    V.left.hom.naturality f
  have hm : A.map f f ≫ V.toSaavedra.mul.hom = (f ▷ I ≫ V.left.hom.app I) ≫ f := by
    change A.map f f ≫ V.left.hom.app J = _
    rw [map_right_left, Category.assoc, hn, Category.assoc]
  constructor
  · intro h
    have : IsIso f := by rw [(U.compatible_iff_eq_comparison V f).1 h]; infer_instance
    exact ⟨U.toSaavedra.tensorCancellable f, by rw [hm, h.left]; rfl⟩
  · intro h
    have : IsIso f := (tensorCancellable_iff_isIso U V f).1 h.cancel
    have hi : f ▷ I ≫ V.left.hom.app I = U.left.hom.app I :=
      (cancel_mono f).mp (hm.symm.trans h.mul.symm)
    have hr (X : C) : X ◁ f ≫ V.right.hom.app X = U.right.hom.app X := by
      apply U.toSaavedra.right.map_injective
      change (_ ≫ _) ▷ I = _ ▷ I
      rw [← V.mixed_triangle, hi, U.triangle]
    exact ⟨(U.left_iff_right V f).2 hr, hr⟩

end CatLib.TensorReassociation
