/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:26:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.BraidImage
public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.TensorCategory.Basic

/-!
# Property F on fusion spaces

An automorphism of a finite semisimple object is detected both on maps
from all simple representatives and on maps into them. The finite list of
representatives therefore detects finiteness of the braid image.
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

section
variable (k : Type*) [Field k] [Preadditive C] [Linear k C]

/-- The braid representation on the space of maps from a label to a
tensor power. -/
def homRep (a X : C) (n : ℕ) :
    GroupOn n →* ((a ⟶ tensorPower X n) ≃ₗ[k] (a ⟶ tensorPower X n)) where
  toFun b := Linear.homCongr k (Iso.refl a) (rep X n b).asIso
  map_one' := by
    ext f
    simp [Linear.homCongr_apply]
  map_mul' b c := by
    ext f
    simp [Aut.mul_asIso, Linear.homCongr_apply]

theorem homRep_apply (a X : C) (n : ℕ) (b : GroupOn n) (f : a ⟶ tensorPower X n) :
    homRep k a X n b f = f ≫ (rep X n b).asIso.hom := by
  change (𝟙 a ≫ f) ≫ _ = _
  rw [Category.id_comp]

end

/-- A finite separating family with finite images detects a finite image. -/
private theorem finite_of_observations {G M I : Type*} [Finite I] {N : I → Type*}
    (f : G → M) (g : ∀ i, M → N i)
    (separates : ∀ x y, (∀ i, g i x = g i y) → x = y)
    (h : ∀ i, (Set.range fun b => g i (f b)).Finite) : (Set.range f).Finite := by
  let (i : I) := (h i).to_subtype
  let p (x : Set.range f) (i : I) : Set.range (fun b => g i (f b)) :=
    ⟨g i x.val, by obtain ⟨b,hb⟩ := x.property; exact ⟨b,congrArg (g i) hb⟩⟩
  exact Finite.of_injective p (fun x y eq => Subtype.ext
    (separates _ _ fun i => congrArg Subtype.val (congrFun eq i)))


private theorem finite_observation {G M N : Type*} (f : G → M) (g : M → N)
    (h : (Set.range f).Finite) : (Set.range fun b => g (f b)).Finite := by
  rw [← Function.comp_def, Set.range_comp]
  exact h.image _

/-- A finite automorphism image on one tensor power gives a finite action
on morphisms into that tensor power, for every source label. -/
theorem homRep_finite_of_rep (k : Type*) [Field k] [Preadditive C] [Linear k C]
    (a X : C) (n : ℕ) (h : (Set.range (rep X n)).Finite) : (Set.range (homRep k a X n)).Finite :=
  finite_observation (rep X n) (fun f => Linear.homCongr k (Iso.refl a) f.asIso) h

/-- Property F gives finite linear images for arbitrary source labels. -/
theorem PropertyF.homRep_finite (h : PropertyF C) (k : Type*) [Field k] [Preadditive C]
    [Linear k C] (X : C) (n : ℕ) (a : C) : (Set.range (homRep k a X n)).Finite :=
  homRep_finite_of_rep k a X n (h X n)

/-- The same statement for maps to a label, using precomposition. -/
theorem PropertyF.into_finite (h : PropertyF C) (X : C) (n : ℕ) (a : C) :
    (Set.range fun b : GroupOn n => fun f : tensorPower X n ⟶ a => (rep X n b).asIso.hom ≫ f).Finite :=
  finite_observation (rep X n) (fun z f => z.asIso.hom ≫ f) (h X n)

section
variable (k : Type*) [Field k] {B : Type*} [Category* B] [FusionCategory k B] [BraidedCategory B]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The condition on the braid images of all tensor powers can be
tested on fusion spaces with simple source. -/
theorem propertyF_iff_homRep :
    PropertyF B ↔ ∀ (X : B) (n : ℕ) (a : B), Simple a → (Set.range (homRep k a X n)).Finite := by
  refine ⟨fun h X n a _ => h.homRep_finite k X n a, ?_⟩
  intro h X n
  let : Finite (SimpleClass B) := FiniteAbelianCategory.finite_simples (k := k)
  apply finite_of_observations (rep X n)
    (fun i : SimpleClass B => fun z => Linear.homCongr k (Iso.refl i.rep) z.asIso) ?_
  · exact fun i => h X n i.rep inferInstance
  · intro x y eq
    apply Aut.ext
    apply Iso.ext
    apply FusionCenter.hom_ext_from_simple k
    intro i f
    simpa only [Linear.homCongr_apply,Iso.refl_inv,Category.id_comp] using DFunLike.congr_fun (eq i) f

/-- Equivalently, use fusion spaces with simple target. -/
theorem propertyF_iff_into :
    PropertyF B ↔ ∀ (X : B) (n : ℕ) (a : B), Simple a →
      (Set.range fun b : GroupOn n => fun f : tensorPower X n ⟶ a =>
        (rep X n b).asIso.hom ≫ f).Finite := by
  refine ⟨fun h X n a _ => h.into_finite X n a, ?_⟩
  intro h X n
  let : Finite (SimpleClass B) := FiniteAbelianCategory.finite_simples (k := k)
  apply finite_of_observations (rep X n)
    (fun i : SimpleClass B => fun z (f : tensorPower X n ⟶ i.rep) => z.asIso.hom ≫ f) ?_
  · exact fun i => h X n i.rep inferInstance
  · intro x y eq
    apply Aut.ext
    apply Iso.ext
    obtain ⟨m,v,⟨e⟩⟩ := FusionCenter.exists_rep_decomposition k (tensorPower X n)
    apply (cancel_mono e.hom).mp
    apply biproduct.hom_ext
    intro j
    simpa only [Category.assoc] using congrFun (eq (v j))
      (e.hom ≫ biproduct.π (fun i => (v i).rep) j)

end
end CatLib.ArtinBraid
