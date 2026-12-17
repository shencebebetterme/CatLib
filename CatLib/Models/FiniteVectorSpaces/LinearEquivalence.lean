/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:46:51 +08:00
-/
module

public import CatLib.Models.FiniteVectorSpaces
public import CatLib.CategoryTheory.Abelian.FiniteWattsEvaluation
public import CatLib.CategoryTheory.Abelian.GeneratorComparison
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-! # Linear endofunctors of finite-dimensional vector spaces

The line is a projective generator with just scalar endomorphisms. Evaluation
therefore detects natural transformations, and every linear autoequivalence
is naturally isomorphic to the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteVectorSpaces

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits FiniteEilenbergWatts
open scoped CatLib.FiniteVectorSpaces
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k]

/-- The isomorphism on the line extends uniquely, since each endomorphism
of the line acts by a scalar and the equivalence is linear. -/
theorem linearEquivalenceIsoId (F : (FGModuleCat.{u} k) ⥤ (FGModuleCat.{u} k)) [F.IsEquivalence] [F.Linear k] :
    Nonempty (F ≅ 𝟭 (FGModuleCat.{u} k)) := by
  let : Simple (regular k) := simple_line k
  let : Projective (regular k) := regular_projective k
  let : Simple (F.obj (regular k)) := simple_obj F _
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨i⟩ := line_iso_simple k (F.obj (regular k))
  have comm (a : regular k ⟶ regular k) : F.map a ≫ i.inv = i.inv ≫ a := by
    obtain ⟨r, hr⟩ := (unit_scalars k).surjective (.of a)
    have e : r • 𝟙 (regular k) = a := congrArg End.asHom hr
    rw [← e, F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  obtain ⟨s, hs, _⟩ := TensorPresentation.existsUnique_natTrans (regular k)
    (F := F) (G := 𝟭 (FGModuleCat.{u} k)) (regular_generates k) i.inv comm
  let : IsIso (s.app (regular k)) := by rw [hs]; infer_instance
  let : IsIso s := TensorPresentation.isIso_of_generator (regular_generates k) s
  exact ⟨asIso s⟩

/-- Tensoring on the left is a faithful representation of vector spaces
by endofunctors. Evaluation on the line recovers each map. -/
theorem curriedAction_faithful : (curriedActionMop (FGModuleCat.{u} k) (FGModuleCat.{u} k)).Faithful where
  map_injective {X Y} f g h := by
    have hc : f ▷ 𝟙_ (FGModuleCat.{u} k) = g ▷ 𝟙_ (FGModuleCat.{u} k) := congrArg (fun t => t.unmop.app (𝟙_ (FGModuleCat.{u} k))) h
    apply (cancel_epi (ρ_ X).hom).mp
    rw [← rightUnitor_naturality, ← rightUnitor_naturality, hc]

/-- Every natural transformation between left tensor products is tensoring
with its component on the line, via the right unitor. -/
theorem curriedAction_full : (curriedActionMop (FGModuleCat.{u} k) (FGModuleCat.{u} k)).Full where
  map_surjective {X Y} t := by
    let f : X ⟶ Y := (ρ_ X).inv ≫ t.unmop.app (𝟙_ (FGModuleCat.{u} k)) ≫ (ρ_ Y).hom
    refine ⟨f, ?_⟩
    apply MonoidalOpposite.hom_ext
    let : ((curriedActionMop (FGModuleCat.{u} k) (FGModuleCat.{u} k)).obj X).unmop.Additive :=
      inferInstanceAs (tensorLeft X).Additive
    let : PreservesFiniteColimits ((curriedActionMop (FGModuleCat.{u} k) (FGModuleCat.{u} k)).obj X).unmop :=
      inferInstanceAs (PreservesFiniteColimits (tensorLeft X))
    apply TensorPresentation.natTrans_ext (regular k) (regular_generates k)
    change f ▷ 𝟙_ (FGModuleCat.{u} k) = t.unmop.app (𝟙_ (FGModuleCat.{u} k))
    apply (cancel_mono (ρ_ Y).hom).mp
    rw [rightUnitor_naturality]
    unfold f
    rw [Iso.hom_inv_id_assoc]

end CatLib.FiniteVectorSpaces
