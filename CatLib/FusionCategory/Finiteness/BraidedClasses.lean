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

public import CatLib.TensorCategory.Basic
public import CatLib.TensorCategory.Ribbon.Structure
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.RibbonEquivalence

/-!
# Braided and ribbon equivalence in families

These relations retain the braided tensor structure and, in the ribbon
case, the twist. The indices may also carry extra choices such as a
numbering of simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u v w

namespace LinearBraidedEquivalence

variable (k : Type*) [Field k] {I : Type w} (C : I → Type u)
  [∀ i, Category.{v} (C i)] [∀ i, FusionCategory k (C i)] [∀ i, BraidedCategory (C i)]

/-- Identify two members when there is a linear braided tensor equivalence. -/
def familySetoid : Setoid I where
  r i j := Nonempty (LinearBraidedEquivalence k (C i) (C j))
  iseqv := ⟨fun _ => ⟨refl⟩, fun ⟨F⟩ => ⟨F.symm⟩, fun ⟨F⟩ ⟨G⟩ => ⟨F.trans G⟩⟩

end LinearBraidedEquivalence

namespace RibbonStructure
section Equivalence
variable (k : Type*) [Field k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [Preadditive C] [Preadditive D] [Preadditive E] [Linear k C] [Linear k D] [Linear k E]
    [RigidCategory C] [RigidCategory D] [RigidCategory E]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

/-- A `k`-linear braided equivalence `F` preserving the ribbon twists,
so `F.map (θᶜ X) = θᴰ (F.obj X)` for every object `X`. -/
def EquivalentOver (r : RibbonStructure C) (s : RibbonStructure D) : Prop :=
  ∃ F : LinearBraidedEquivalence k C D,
    ∀ X, F.equiv.functor.map (r.θ.hom.app X) = s.θ.hom.app (F.equiv.functor.obj X)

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

theorem EquivalentOver.refl (r : RibbonStructure C) : EquivalentOver k r r :=
  ⟨LinearBraidedEquivalence.refl,fun _ => rfl⟩

variable {k} {r : RibbonStructure C} {s : RibbonStructure D} {t : RibbonStructure E}

theorem EquivalentOver.symm (h : EquivalentOver k r s) : EquivalentOver k s r := by
  obtain ⟨F,hF⟩ := h
  refine ⟨F.symm,fun X => ?_⟩
  change F.equiv.inverse.map (s.θ.hom.app X) = r.θ.hom.app (F.equiv.inverse.obj X)
  apply F.equiv.functor.map_injective
  rw [hF]
  apply (cancel_mono (F.equiv.counitIso.hom.app X)).mp
  exact (F.equiv.counitIso.hom.naturality (s.θ.hom.app X)).trans
    (s.θ.hom.naturality (F.equiv.counitIso.hom.app X))

theorem EquivalentOver.trans (h : EquivalentOver k r s) (g : EquivalentOver k s t) :
    EquivalentOver k r t := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := g
  refine ⟨F.trans G,fun X => ?_⟩
  exact (congrArg G.equiv.functor.map (hF X)).trans (hG _)

end Equivalence

variable (k : Type*) [Field k] {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, FusionCategory k (C i)] [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i))

/-- Two indices represent the same ribbon category if they are related
by a linear braided equivalence preserving the twist. -/
def familySetoid : Setoid I where
  r i j := EquivalentOver k (r i) (r j)
  iseqv := ⟨fun _ => EquivalentOver.refl k _,fun h => h.symm,fun h g => h.trans g⟩

end RibbonStructure
end CatLib
