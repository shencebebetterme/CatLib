/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:06:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.Postcomposition
public import CatLib.TensorCategory.Module.RestrictStable
public import CatLib.TensorCategory.Module.SummandTransformations
public import Mathlib.CategoryTheory.HomCongr

/-! # Restriction between two families of full module subcategories

When two additive module functors send each summand into the same
stable full subcategory of the target, restriction is bijective on
transformations. The target subcategories may overlap. A smaller
family of summands suffices if all transformations vanish on the others.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsInternalModuleDirectSum
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleFunctor
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
    [MonoidalLeftAction C M] [Category* N] [Preadditive N] [MonoidalLeftAction C N]
    [∀ L : C, (actionLeft N L).Additive] {I : Type*} {S : I → ObjectProperty M}
    (d : IsInternalModuleDirectSum C S)
    {J : Type*} (u : J → I) {T : J → ObjectProperty N}
    (q : ∀ i, IsModuleSubcategory C (T i))
    (F G : ModuleFunctor C M N) [F.toFunctor.Additive] [G.toFunctor.Additive]

local notation "inc" => (fun i => fullSubcategoryModuleInclusion _ (d.stable i))

section Supported
variable (hf : ∀ i (m : (S (u i)).FullSubcategory), T i (F.toFunctor.obj m.obj))
    (hg : ∀ i (m : (S (u i)).FullSubcategory), T i (G.toFunctor.obj m.obj))
local notation "RF" => (fun i => restrict (d.stable (u i)) (q i) F (hf i))
local notation "RG" => (fun i => restrict (d.stable (u i)) (q i) G (hg i))

/-- Only summands for which a nonzero transformation can exist need to be
retained. There is no finiteness assumption on either set of indices. -/
def restrictHomEquivOn (hu : Function.Injective u)
    (hz : ∀ i, i ∉ Set.range u → ∀ (m : (S i).FullSubcategory)
      (f : F.toFunctor.obj m.obj ⟶ G.toFunctor.obj m.obj), f = 0) :
    letI := fun i => fullSubcategoryAction _ (d.stable i)
    letI := fun i => fullSubcategoryAction _ (q i)
    (F ⟶ G) ≃ (∀ i, RF i ⟶ RG i) := by
  letI := fun i => fullSubcategoryAction _ (d.stable i)
  letI := fun i => fullSubcategoryAction _ (q i)
  let H (i : I) := ((inc i).comp F ⟶ (inc i).comp G)
  have cut : Function.Bijective (fun a : ∀ i, H i => fun j => a (u j)) := by
    constructor
    · intro a b h
      funext i
      by_cases e : i ∈ Set.range u
      · obtain ⟨j, rfl⟩ := e
        exact congrFun h j
      · apply ModuleFunctor.Hom.ext
        apply NatTrans.ext
        funext m
        exact (hz i e m _).trans (hz i e m _).symm
    · intro a
      have ext (i : I) : ∃ b : H i, ∀ j (e : u j = i), (e ▸ a j : H i) = b := by
        by_cases h : i ∈ Set.range u
        · obtain ⟨j, rfl⟩ := h
          refine ⟨a j, ?_⟩
          intro l e
          obtain rfl := hu e
          rfl
        · exact ⟨0, fun j e => (h ⟨j, e⟩).elim⟩
      choose b hb using ext
      exact ⟨b, funext fun j => (hb _ j rfl).symm⟩
  let W (i : J) : (RF i ⟶ RG i) ≃ H (u i) := by
    let L := fullSubcategoryModuleInclusion _ (q i)
    letI : L.toFunctor.Faithful := inferInstanceAs (T i).ι.Faithful
    letI : L.toFunctor.Full := inferInstanceAs (T i).ι.Full
    exact (postcomposeFullyFaithful (M := (S (u i)).FullSubcategory) L).homEquiv.trans
      (Iso.homCongr (restrictInclusion (d.stable (u i)) (q i) (F := F) (hf i))
        (restrictInclusion (d.stable (u i)) (q i) (F := G) (hg i)))
  let R := fun (a : F ⟶ G) i =>
    restrictHom (d.stable (u i)) (q i) (F := F) (G := G) (hf i) (hg i) a
  have eq : (Equiv.piCongrRight W) ∘ R =
      (fun a : ∀ i, H i => fun j => a (u j)) ∘ ⇑(d.moduleHomEquiv F G) := by
    funext a i
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change 𝟙 _ ≫ a.hom.app m.obj ≫ 𝟙 _ = a.hom.app m.obj
    rw [Category.id_comp, Category.comp_id]
  exact Equiv.ofBijective R ((Function.Bijective.of_comp_iff' (Equiv.piCongrRight W).bijective R).mp
    (by rw [eq]; exact cut.comp (d.moduleHomEquiv F G).bijective))

end Supported

/-- The full target subcategories retain all equivariant transformations. -/
def restrictHomEquiv {T : I → ObjectProperty N} (q : ∀ i, IsModuleSubcategory C (T i))
    (F G : ModuleFunctor C M N) [F.toFunctor.Additive] [G.toFunctor.Additive]
    (hf : ∀ i (m : (S i).FullSubcategory), T i (F.toFunctor.obj m.obj))
    (hg : ∀ i (m : (S i).FullSubcategory), T i (G.toFunctor.obj m.obj)) :
    letI := fun i => fullSubcategoryAction _ (d.stable i)
    letI := fun i => fullSubcategoryAction _ (q i)
    (F ⟶ G) ≃ (∀ i, restrict (d.stable i) (q i) F (hf i) ⟶
      restrict (d.stable i) (q i) G (hg i)) :=
  d.restrictHomEquivOn id q F G hf hg Function.injective_id
    (fun i h => (h ⟨i, rfl⟩).elim)

end CatLib.IsInternalModuleDirectSum
