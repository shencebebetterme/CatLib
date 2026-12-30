/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:03:23 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SupportIdempotent
public import CatLib.FusionCategory.DualUnit
public import CatLib.TensorCategory.Module.SimpleSupport
public import CatLib.TensorCategory.Semisimple.FusionConstructors

/-! # Stable simple classes of a semisimple module category

For a stable set `S` of simple classes, the projector onto the summands
in `S` is equivariant. Rigidity implies that the complement is stable
as well. This detects indecomposability from the identity module functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C M : Type*} [Category* C] [Category* M] [MonoidalCategory C] [Abelian M]
  [MonoidalLeftAction C M] (S : Set (SimpleClass M))

variable (ss : ∀ m : M, IsFiniteSemisimple m)

variable [RightRigidCategory C] [∀ X : C, (actionLeft M X).Additive]

/-- Projection onto a stable set of summands satisfies `p_(X·m) = X · p_m`. -/
def IsStableSimpleSupport.projector (h : IsStableSimpleSupport (C := C) S) :
    ModuleFunctor.id C M ⟶ ModuleFunctor.id C M where
  hom := Semisimple.supportProjector S ss
  comm X m := by
    let p := Semisimple.supportProjector S ss
    let F := actionLeft M X
    change 𝟙 _ ≫ p.app (F.obj m) = F.map (p.app m) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact (Semisimple.map_supportProjector_iff ss S ss S F).mpr
      (fun _ _ ⟨f,hf⟩ => h.mem_iff_of_nonzero ss X f hf) m

section Orbits
omit [RightRigidCategory C] [∀ X : C, (actionLeft M X).Additive]
include ss in
/-- In an indecomposable semisimple module category every simple `t` is
a quotient of some `X · s`, for any chosen simple `s`. -/
theorem IsIndecomposableSemisimpleAction.exists_translate_epi
    (h : IsIndecomposableSemisimpleAction (C := C) (M := M)) (s t : SimpleClass M) :
    ∃ (X : C) (f : X ⊙ₗ s.rep ⟶ t.rep), Epi f := by
  let P : Set (SimpleClass M) := {j | ∃ (X : C) (f : X ⊙ₗ s.rep ⟶ j.rep), Epi f}
  refine h P ⟨s, 𝟙_ C, (λₗ[C] s.rep).hom, inferInstanceAs (Epi (λₗ[C] s.rep).hom)⟩ ?_ t
  intro i hi Y n v he j
  obtain ⟨X, f, ef⟩ := hi
  obtain ⟨e⟩ := he
  let := (ss (X ⊙ₗ s.rep)).isSplitEpi f
  let F := actionLeft M Y
  let g := (αₗ Y X s.rep).hom ≫ F.map f ≫ e.hom ≫ biproduct.π (fun j => (v j).rep) j
  exact ⟨Y ⊗ X, g, inferInstanceAs (Epi ((αₗ Y X s.rep).hom ≫ F.map f ≫ e.hom ≫ biproduct.π _ j))⟩

include ss in
/-- Finitely many acting simples imply finitely many module simples in a
semisimple module category with no proper stable support. When
nonempty they all occur in the finite family `X_i · s` for a single simple module `s`. -/
theorem IsIndecomposableSemisimpleAction.finite_simples [Abelian C]
    [Finite (SimpleClass C)]
    [∀ m : M, (actionRight C m).Additive]
    (h : IsIndecomposableSemisimpleAction (C := C) (M := M)) (sc : ∀ X : C, IsFiniteSemisimple X) :
    Finite (SimpleClass M) := by
  by_cases hn : Nonempty (SimpleClass M)
  case neg =>
    let : IsEmpty (SimpleClass M) := ⟨fun x => hn ⟨x⟩⟩
    infer_instance
  let s := Classical.choice hn
  let F := actionRight C s.rep
  choose n v e using fun i : SimpleClass C => (ss (F.obj i.rep)).exists_rep_decomposition
  let label (p : (i : SimpleClass C) × Fin (n i)) := v p.1 p.2
  apply Finite.of_surjective label
  intro j
  obtain ⟨X, f, ef⟩ := h.exists_translate_epi ss s j
  by_contra! miss
  apply id_nonzero j.rep
  apply (cancel_epi f).mp
  rw [Category.comp_id, comp_zero]
  apply Semisimple.map_ext_simple F (sc X)
  intro i a
  rw [comp_zero]
  let iso := (e i).some
  apply (cancel_epi iso.inv).mp
  apply biproduct.hom_ext'
  intro t
  rw [comp_zero, comp_zero]
  by_contra ne
  let := isIso_of_hom_simple ne
  apply miss ⟨i,t⟩
  change v i t = j
  simpa using SimpleClass.of_eq_iff.mpr ⟨asIso (biproduct.ι (fun t => (v i t).rep) t ≫ iso.inv ≫ F.map a ≫ f)⟩

include ss in
/-- Finite support of the acting category suffices for finite
abelianness of an indecomposable semisimple, locally finite action. -/
theorem IsIndecomposableSemisimpleAction.finiteAbelian (k : Type*) [Field k]
    [Abelian C] [Finite (SimpleClass C)] [Linear k M] [LocallyFinite k M]
    [∀ m : M, (actionRight C m).Additive]
    (h : IsIndecomposableSemisimpleAction (C := C) (M := M)) (sc : ∀ X : C, IsFiniteSemisimple X) :
    FiniteAbelianCategory k M := by
  let := h.finite_simples ss sc
  exact FiniteAbelianCategory.ofSemisimple k M ss

end Orbits

section Scalars
variable (k : Type*) [Field k] [Linear k M] [∀ X : C, (actionLeft M X).Linear k]
include ss in
/-- Scalar endomorphisms of the identity module functor force indecomposability.
A projector taking values `1` and `0` on distinct simple summands would be nonscalar. -/
theorem indecomposable_of_dualUnitScalars
    (scalar : Function.Surjective (algebraMap k (End (𝟙_ (DualModuleCategory C M k))))) :
    IsIndecomposableSemisimpleAction (C := C) (M := M) := by
  intro S hs closed
  obtain ⟨i, hi⟩ := hs
  let h : IsStableSimpleSupport (C := C) S := closed
  let p := h.projector S ss
  let f : End (𝟙_ (DualModuleCategory C M k)) := .of (ObjectProperty.homMk p).mop
  obtain ⟨r, hr⟩ := scalar f
  have val (j : SimpleClass M) : r • 𝟙 j.rep = if j ∈ S then 𝟙 _ else 0 :=
    (congrArg (fun a : End (𝟙_ (DualModuleCategory C M k)) => a.asHom.unmop.hom.hom.app j.rep) hr).trans
      (Semisimple.supportProjector_rep S ss j)
  have one : r = 1 := smul_left_injective k (id_nonzero i.rep)
    (by change r • 𝟙 i.rep = 1 • 𝟙 i.rep; rw [val, ite_eq_left hi, one_smul])
  intro j
  by_contra hj
  exact id_nonzero j.rep (by simpa only [one, one_smul, ite_eq_right hj] using val j)
end Scalars

end CatLib
