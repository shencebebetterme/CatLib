/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:58:13 +08:00
-/
module

public import CatLib.FusionCategory.Morita.InvertibleClasses
public import Mathlib.CategoryTheory.Groupoid

/-! # The groupoid of invertible bimodules

An arrow remembers a bimodule equivalence up to bimodule natural isomorphism.
Its connected component remembers only the bimodule equivalence class.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
and quantum-topology R1248 (4934c65), copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v

/-- Invertible endobimodules with their two given actions and interchange. -/
abbrev BrauerPicard (k : Type u) [Field k] (C : Type (u+1)) [Category.{u} C]
    [FusionCategory k C] := InvertibleBimoduleRepresentative.{u+1,u} k C C

namespace InvertibleBimoduleRepresentative
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]
    {M N P : InvertibleBimoduleRepresentative.{v,u} k C D}

/-- Equivalence of arrows uses the full bimodule functor, including both lineators. -/
def arrowSetoid (M N : InvertibleBimoduleRepresentative.{v,u} k C D) :
    Setoid (BimoduleCategoryEquivalence C D M.val.carrier N.val.carrier) :=
  Setoid.comap BimoduleCategoryEquivalence.functor (isIsomorphicSetoid _)

/-- Composition on representatives descends by whiskering in both variables. -/
def compose (f : Quotient (arrowSetoid M N)) (g : Quotient (arrowSetoid N P)) :
    Quotient (arrowSetoid M P) :=
  Quotient.liftOn₂ f g (fun S T => Quotient.mk _ (S.trans T)) (by
    rintro S T S' T' ⟨a⟩ ⟨b⟩
    exact Quotient.sound ⟨(BimoduleFunctor.postcompose T.functor).mapIso a ≪≫
      (BimoduleFunctor.precompose S'.functor).mapIso b⟩)

/-- The category of classes of bimodule equivalences, before introducing inversion. -/
@[instance_reducible] def arrowCategory (k : Type*) [Field k] (C D : Type*)
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D] : Category (InvertibleBimoduleRepresentative.{v,u} k C D) where
  Hom M N := Quotient (arrowSetoid M N)
  id M := Quotient.mk _ (BimoduleCategoryEquivalence.refl C D M.val.carrier)
  comp := compose
  id_comp f := Quotient.inductionOn f fun S =>
    Quotient.sound ⟨BimoduleFunctor.leftUnitor S.functor⟩
  comp_id f := Quotient.inductionOn f fun S =>
    Quotient.sound ⟨BimoduleFunctor.rightUnitor S.functor⟩
  assoc f g h := Quotient.inductionOn₃ f g h fun S T U =>
    Quotient.sound ⟨BimoduleFunctor.associator S.functor T.functor U.functor⟩

/-- Composition is composition of bimodule equivalences. Their units and
counits identify both composites with the corresponding identity. -/
instance groupoid : Groupoid (InvertibleBimoduleRepresentative.{v,u} k C D) := by
  letI := arrowCategory.{u,v} k C D
  apply Groupoid.ofIsIso
  intro M N f
  refine Quotient.inductionOn f fun S => ?_
  exact ⟨⟨Quotient.mk _ S.symm, Quotient.sound ⟨S.unitIso.symm⟩,
    Quotient.sound ⟨S.counitIso⟩⟩⟩

/-- The arrow represented by a bimodule equivalence. -/
def ofEquivalence (T : BimoduleCategoryEquivalence C D M.val.carrier N.val.carrier) : M ⟶ N :=
  Quotient.mk (arrowSetoid M N) T

theorem ofEquivalence_eq_iff (S T : BimoduleCategoryEquivalence C D M.val.carrier N.val.carrier) :
    ofEquivalence S = ofEquivalence T ↔ Nonempty (S.functor ≅ T.functor) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

@[simp] theorem ofEquivalence_refl (M : InvertibleBimoduleRepresentative.{v,u} k C D) :
    ofEquivalence (BimoduleCategoryEquivalence.refl C D M.val.carrier) = 𝟙 M := rfl

@[simp] theorem ofEquivalence_trans (S : BimoduleCategoryEquivalence C D M.val.carrier N.val.carrier)
    (T : BimoduleCategoryEquivalence C D N.val.carrier P.val.carrier) :
    ofEquivalence (S.trans T) = ofEquivalence S ≫ ofEquivalence T := rfl

@[simp] theorem ofEquivalence_symm (S : BimoduleCategoryEquivalence C D M.val.carrier N.val.carrier) :
    ofEquivalence S.symm = inv (ofEquivalence S) :=
  IsIso.eq_inv_of_hom_inv_id (Quotient.sound ⟨S.unitIso.symm⟩)

theorem ofEquivalence_surjective :
    Function.Surjective (ofEquivalence (M := M) (N := N)) :=
  fun f => Quotient.inductionOn f fun S => ⟨S,rfl⟩

/-- The connected components of the groupoid recover the invertible bimodule classes. -/
theorem nonempty_hom_iff (M N : InvertibleBimoduleRepresentative.{v,u} k C D) :
    Nonempty (M ⟶ N) ↔ InvertibleBimoduleClass.of M = InvertibleBimoduleClass.of N := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨S,_⟩ := ofEquivalence_surjective f
    exact Quotient.sound ⟨S⟩
  · intro h
    obtain ⟨S⟩ := Quotient.exact h
    exact ⟨ofEquivalence S⟩

end InvertibleBimoduleRepresentative

namespace BrauerPicard
export InvertibleBimoduleRepresentative (ofEquivalence ofEquivalence_eq_iff ofEquivalence_refl
  ofEquivalence_trans ofEquivalence_symm ofEquivalence_surjective nonempty_hom_iff)
end BrauerPicard
end CatLib
