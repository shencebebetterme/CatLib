module

public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.FusionCategory.DualUnit
public import CatLib.TensorCategory.Module.ActionDualAdjunction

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

/-- A set of simple classes is stable if every simple summand of `X · s`
belongs to it whenever `s` does. -/
def IsStableSimpleSupport : Prop :=
  ∀ i ∈ S, ∀ (X : C) (n : ℕ) (v : Fin n → SimpleClass M),
    Nonempty (X ⊙ₗ i.rep ≅ ⨁ fun j => (v j).rep) → ∀ j, v j ∈ S

variable (ss : ∀ m : M, IsFiniteSemisimple m)

namespace IsStableSimpleSupport
variable {S} (h : IsStableSimpleSupport (C := C) S)
include h ss

/-- A nonzero `t → X · s` detects membership of `t` in every stable
set containing `s`. -/
theorem of_nonzero {i j : SimpleClass M} (hi : i ∈ S) (X : C) (f : j.rep ⟶ X ⊙ₗ i.rep)
    (nz : f ≠ 0) : j ∈ S := by
  obtain ⟨n, v, ⟨e⟩⟩ := (ss (X ⊙ₗ i.rep)).exists_rep_decomposition
  by_contra hj
  apply nz
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro t
  rw [zero_comp, zero_comp]
  by_contra ne
  let := isIso_of_hom_simple ne
  have eq : j = v t := by
    simpa using SimpleClass.of_eq_iff.mpr ⟨asIso ((f ≫ e.hom) ≫ biproduct.π _ t)⟩
  exact hj (eq ▸ h i hi X n v ⟨e⟩ t)

variable [RightRigidCategory C] [∀ X : C, (actionLeft M X).Additive]

/-- Rigidity identifies the support on both ends of a nonzero
`t → X · s`, via its mate `Xᘁ · t → s`. -/
theorem mem_iff_of_nonzero {i j : SimpleClass M} (X : C) (f : j.rep ⟶ X ⊙ₗ i.rep)
    (nz : f ≠ 0) : i ∈ S ↔ j ∈ S := by
  refine ⟨fun hi => h.of_nonzero ss hi X f nz, fun hj => ?_⟩
  let a := actionDualAdjunction M X (Xᘁ)
  let g := (a.homEquiv j.rep i.rep).symm f
  have ng : g ≠ 0 := by
    intro z
    apply nz
    rw [← (a.homEquiv j.rep i.rep).apply_symm_apply f]
    change a.homEquiv j.rep i.rep g = _
    rw [z, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  let := epi_of_nonzero_to_simple ng
  let := (ss ((Xᘁ : C) ⊙ₗ j.rep)).isSplitEpi g
  exact h.of_nonzero ss hj (Xᘁ) (section_ g) (fun z => id_nonzero i.rep
    ((IsSplitEpi.id g).symm.trans (by rw [z, zero_comp])))

end IsStableSimpleSupport

/-- The natural projection is the identity on simple summands in `S` and
zero on the others. Its definition uses only semisimplicity. -/
def Semisimple.supportProjector : 𝟭 M ⟶ 𝟭 M :=
  Semisimple.extend (𝟭 M) (𝟭 M) ss (fun i => if i ∈ S then 𝟙 _ else 0) (by
    intro i j f
    by_cases hf : f = 0
    · simp [hf]
    let := isIso_of_hom_simple hf
    have eq : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
    subst j
    split <;> simp)

theorem Semisimple.supportProjector_rep (i : SimpleClass M) :
    (supportProjector S ss).app i.rep = if i ∈ S then 𝟙 _ else 0 := extend_rep ..

variable [RightRigidCategory C] [∀ X : C, (actionLeft M X).Additive]

/-- Projection onto a stable set of summands satisfies `p_(X·m) = X · p_m`. -/
def IsStableSimpleSupport.projector (h : IsStableSimpleSupport (C := C) S) :
    ModuleFunctor.id C M ⟶ ModuleFunctor.id C M where
  hom := Semisimple.supportProjector S ss
  comm X m := by
    let p := Semisimple.supportProjector S ss
    let F := actionLeft M X
    have onSimple (i : SimpleClass M) : p.app (F.obj i.rep) = F.map (p.app i.rep) := by
      apply Semisimple.map_ext_simple (𝟭 M) (ss _)
      intro j f
      change f ≫ p.app _ = f ≫ F.map (p.app i.rep)
      rw [show f ≫ p.app _ = p.app j.rep ≫ f from p.naturality f]
      change (Semisimple.supportProjector S ss).app j.rep ≫ f = f ≫ F.map ((Semisimple.supportProjector S ss).app i.rep)
      rw [Semisimple.supportProjector_rep, Semisimple.supportProjector_rep]
      by_cases z : f = 0
      · simp [z]
      have eq := h.mem_iff_of_nonzero ss X f z
      by_cases hi : i ∈ S
      · simp [hi, eq.mp hi]
      · have hj : j ∉ S := fun hj => hi (eq.mpr hj)
        simp [hi, hj]
    change 𝟙 _ ≫ p.app (F.obj m) = F.map (p.app m) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply Semisimple.map_ext_simple F (ss m)
    intro i f
    change F.map f ≫ p.app (F.obj m) = F.map f ≫ F.map (p.app m)
    erw [show F.map f ≫ p.app _ = p.app _ ≫ F.map f from p.naturality (F.map f),
      onSimple, ← F.map_comp, ← F.map_comp]
    exact congrArg F.map (p.naturality f).symm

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
nonzero indecomposable semisimple module category. They all occur in the
finite family `X_i · s` for a single simple module `s`. -/
theorem IsIndecomposableSemisimpleAction.finite_simples [Abelian C]
    [Finite (SimpleClass C)] [Nonempty (SimpleClass M)]
    [∀ m : M, (actionRight C m).Additive]
    (h : IsIndecomposableSemisimpleAction (C := C) (M := M)) (sc : ∀ X : C, IsFiniteSemisimple X) :
    Finite (SimpleClass M) := by
  let s := Classical.choice (inferInstance : Nonempty (SimpleClass M))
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
