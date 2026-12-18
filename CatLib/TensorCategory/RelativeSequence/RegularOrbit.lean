/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:34:19 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Recognition
public import CatLib.CategoryTheory.Abelian.EssentialImageCovers

/-! # Relative exactness for a regular module category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
open scoped MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear
variable (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)

/-- A fully faithful orbit has trivial internal end. -/
def unitEnd (A : Type*) [Category* A] [MonoidalCategory A] {M : Type*}
    [Category* M] [MonoidalLeftAction A M] (m : M)
    [(actionRight A m).Full] [(actionRight A m).Faithful] :
    ModuleInternalHom A m m (𝟙_ A) where
  homEquiv {X} := (Functor.FullyFaithful.ofFullyFaithful (actionRight A m)).homEquiv.trans
    ((Iso.refl _).homCongr (λₗ[A] m))
  homEquiv_comp {X Y} f g := by
    change 𝟙 _ ≫ (actionRight A m).map (f ≫ g) ≫ _ =
      (actionRight A m).map f ≫ 𝟙 _ ≫ (actionRight A m).map g ≫ _
    simp

variable [i.Full] (m : M) [(actionRight A m).Full] [(actionRight A m).Faithful]

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] [LinearModuleCategory A M k] in
include lin in
theorem orbit_full (h : Closed i T) :
    (actionRight B ((slice T).obj m)).Full := by
  let := RestrictAction.right i B
  let t := unitEnd A m
  let R := (pairing i T lin).obj
  have ev : t.eval = (λₗ[A] m).hom := by
    change 𝟙 _ ≫ (actionRight A m).map (𝟙 _) ≫ _ = _
    simp
  constructor
  intro X Y g
  obtain ⟨f,hf⟩ := (contract_bijective i T lin t h X Y).surjective g
  refine ⟨f ≫ (ρᵣ[A] Y).hom,?_⟩
  change R.contract (𝟙_ A) f t.eval = g at hf
  rw [ev,BalancedBifunctor.contract,R.unit,← R.toFunctor.map_comp] at hf
  have eq : (f ×ₘ 𝟙 m) ≫ ((ρᵣ[A] Y).hom ×ₘ 𝟙 m) = ((f ≫ (ρᵣ[A] Y).hom) ×ₘ 𝟙 m) :=
    Prod.hom_ext rfl (Category.id_comp _)
  rw [eq] at hf
  change ((f ≫ (ρᵣ[A] Y).hom) ⊙ₗₘ (slice T).map (𝟙 m)) = g at hf
  rw [(slice T).map_id,actionHom_id] at hf
  exact hf

include lin in
/-- If A acts regularly at m then B acts regularly at 𝟙 ⊠ m.
No semisimplicity assumption is needed. -/
theorem orbit_equivalence (h : IsExact i T) (e : Extends i T)
    (ta : TransitiveAction A M) (hm : ¬ IsZero m) :
    (actionRight B ((slice T).obj m)).IsEquivalence := by
  have c := (e.normal_iff ⟨m,hm⟩).mp h.2
  let := orbit_full i T lin m c
  let F := actionRight B ((slice T).obj m)
  let := RingCategory.simpleUnit (C := B) k
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : F.Faithful := faithful_of_detects_zero F
    (actionRight_detects_zero (C := B) _ (slice_nonzero hm))
  have tb := e.transitive h.1 ta
  have gen := (generator_iff_composition_factors k (ModuleWeight.exact k tb)
    ((slice T).obj m)).mpr (fun s => tb _ (slice_nonzero hm) s.rep)
  let := essSurj_of_full_of_quotients F gen
  exact {}

end RelativeSequence
end CatLib
