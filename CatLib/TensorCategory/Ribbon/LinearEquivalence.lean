/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:02:40 +08:00
-/
/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:39:15 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Structure
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.RibbonEquivalence
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Linear ribbon equivalence

The scalar semiring, objects and Hom spaces need not live in the same
universe. Only right duals enter the compatibility with the twist.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

namespace TensorCategory.PreservesTwist

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {r : 𝟭 C ≅ 𝟭 C} {s : 𝟭 D ≅ 𝟭 D} {t : 𝟭 E ≅ 𝟭 E}

theorem comp {F : C ⥤ D} {G : D ⥤ E} (h : PreservesTwist F r s) (g : PreservesTwist G s t) :
    PreservesTwist (F ⋙ G) r t :=
  fun X => (congrArg G.map (h X)).trans (g _)

theorem inverse {F : C ≌ D} (h : PreservesTwist F.functor r s) :
    PreservesTwist F.inverse s r := by
  intro X
  apply F.functor.map_injective
  rw [h _]
  apply (cancel_mono (F.counitIso.hom.app X)).mp
  exact (F.counitIso.hom.naturality (s.hom.app X)).trans
    (s.hom.naturality (F.counitIso.hom.app X))

end TensorCategory.PreservesTwist

namespace RibbonStructure
section Semiring
variable (k : Type*) [CommSemiring k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [Preadditive C] [Preadditive D] [Preadditive E] [Linear k C] [Linear k D] [Linear k E]
    [RightRigidCategory C] [RightRigidCategory D] [RightRigidCategory E]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

/-- A `k`-linear braided equivalence `F` preserving the ribbon twists,
so `F.map (θᶜ X) = θᴰ (F.obj X)` for every object `X`. -/
def EquivalentOver (r : RibbonStructure C) (s : RibbonStructure D) : Prop :=
  ∃ F : LinearBraidedEquivalence k C D,
    ∀ X, F.equiv.functor.map (r.θ.hom.app X) = s.θ.hom.app (F.equiv.functor.obj X)

theorem EquivalentOver.refl (r : RibbonStructure C) : EquivalentOver k r r :=
  ⟨LinearBraidedEquivalence.refl,fun _ => rfl⟩

variable {k} {r : RibbonStructure C} {s : RibbonStructure D} {t : RibbonStructure E}

theorem EquivalentOver.symm (h : EquivalentOver k r s) : EquivalentOver k s r := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F.symm, TensorCategory.PreservesTwist.inverse (F := F.equiv) (r := r.θ) (s := s.θ) hF⟩

theorem EquivalentOver.trans (h : EquivalentOver k r s) (g : EquivalentOver k s t) :
    EquivalentOver k r t := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := g
  exact ⟨F.trans G, TensorCategory.PreservesTwist.comp (F := F.equiv.functor) (G := G.equiv.functor)
    (r := r.θ) (s := s.θ) (t := t.θ) hF hG⟩

end Semiring

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [RightRigidCategory C] [RightRigidCategory D]
    [BraidedCategory C] [BraidedCategory D]

/-- A bundled equivalence is equivalent to the functor formulation with
the same twist components and with exactness supplied by the equivalence. -/
theorem equivalentOver_iff_isRibbonEquivalent (r : RibbonStructure C) (s : RibbonStructure D) :
    EquivalentOver k r s ↔ TensorCategory.IsRibbonEquivalent k r.θ s.θ := by
  constructor
  · rintro ⟨F,h⟩
    exact ⟨r.isRibbonTwist,s.isRibbonTwist,F.equiv.functor,F.braided,
      IsFaithfulExactLinear.of_isEquivalence _,inferInstance,h⟩
  · rintro ⟨_,_,F,b,h,e,t⟩
    exact ⟨{ equiv := F.asEquivalence, braided := b, additive := h.additive, linear := h.linear }, t⟩

end RibbonStructure

universe u v w

namespace LinearBraidedEquivalence

variable (k : Type*) [CommSemiring k] {I : Type w} (C : I → Type u)
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]

/-- Identify two members when there is a linear braided tensor equivalence. -/
def familySetoid : Setoid I where
  r i j := Nonempty (LinearBraidedEquivalence k (C i) (C j))
  iseqv := ⟨fun _ => ⟨refl⟩, fun ⟨F⟩ => ⟨F.symm⟩, fun ⟨F⟩ ⟨G⟩ => ⟨F.trans G⟩⟩

end LinearBraidedEquivalence

namespace RibbonStructure

variable (k : Type*) [CommSemiring k] {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
    [∀ i, RightRigidCategory (C i)] (r : ∀ i, RibbonStructure (C i))

/-- Two indices represent the same ribbon category if they are related
by a linear braided equivalence preserving the twist. -/
def familySetoid : Setoid I where
  r i j := EquivalentOver k (r i) (r j)
  iseqv := ⟨fun _ => EquivalentOver.refl k _,fun h => h.symm,fun h g => h.trans g⟩

end RibbonStructure

end CatLib
