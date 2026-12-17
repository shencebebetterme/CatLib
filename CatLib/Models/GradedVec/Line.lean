/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.GradedVec.Basic
public import CatLib.TensorCategory.Laws
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! # Homogeneous lines and finite-dimensional graded vector spaces -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CatLib.GradedVec

universe u

variable (k : Type u) [Field k] {G : Type u}

/-- The homogeneous line in degree `g`. Its fibre in degree `i` consists of functions
from the equality `g = i` to the field, so it is the field at `g` and zero elsewhere. -/
def line (g : G) : GradedVec k G := by
  classical
  let V (i : G) := ModuleCat.of k (PLift (g = i) → k)
  refine ⟨Discrete.functor V, (Set.finite_singleton g).subset ?_, fun i ↦ ?_⟩
  · intro i hi
    by_contra h
    have : IsEmpty (PLift (g = i)) := ⟨fun e ↦ h e.down.symm⟩
    exact not_nontrivial_iff_subsingleton.mpr (inferInstance : Subsingleton (PLift (g = i) → k)) hi
  · change Module.Finite k (PLift (g = i) → k)
    infer_instance

/-- Evaluating a graded vector space and its morphisms at `g`. -/
abbrev eval (g : G) : GradedVec k G ⥤ ModuleCat.{u} k :=
  (IsFinite k G).ι ⋙ (evaluation _ _).obj ⟨g⟩

/-- Evaluation at the unique proof of `g = g` identifies the degree-`g` fibre with `k`. -/
def lineSelf (g : G) : (eval k g).obj (line k g) ≅ ModuleCat.of k k := by
  letI : Unique (PLift (g = g)) := ⟨⟨⟨rfl⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
  exact (LinearEquiv.piUnique k (fun _ : PLift (g = g) ↦ k)).toModuleIso

/-- Away from its defining degree a homogeneous line has zero fibre. -/
theorem line_off {g i : G} (h : g ≠ i) : Subsingleton ((eval k i).obj (line k g)) := by
  have : IsEmpty (PLift (g = i)) := ⟨fun e ↦ h e.down⟩
  exact inferInstanceAs (Subsingleton (PLift (g = i) → k))

/-- A map to a homogeneous line is determined by its component in the supporting degree. -/
theorem hom_ext_to_line {X : GradedVec k G} {g : G} {f h : X ⟶ line k g}
    (eq : (eval k g).map f = (eval k g).map h) : f = h := by
  apply (IsFinite k G).ι.map_injective
  apply NatTrans.ext
  funext ⟨i⟩
  by_cases hi : g = i
  · subst i
    exact eq
  · have := line_off k hi
    ext x
    exact @Subsingleton.elim _ (line_off k hi) _ _

/-- A monomorphism into a homogeneous line can be tested in its supporting degree. -/
instance simple_line (g : G) : Simple (line k g) where
  mono_isIso_iff_nonzero {Y} f _ := by
    let E := eval k g
    have : Simple (E.obj (line k g)) := by
      have : Simple (ModuleCat.of k k) := simple_iff_isSimpleModule.mpr inferInstance
      exact Simple.of_iso (lineSelf k g)
    have : Mono (E.map f) := (eval k g).map_mono f
    constructor
    · intro _ hf
      apply (Simple.mono_isIso_iff_nonzero (E.map f)).1 inferInstance
      simp [hf]
    · intro hf
      have nonzero : E.map f ≠ 0 := fun h ↦ hf (hom_ext_to_line k (by simpa [E] using h))
      have : IsIso (E.map f) := isIso_of_mono_of_nonzero nonzero
      suffices IsIso ((IsFinite k G).ι.map f) from isIso_of_reflects_iso f (IsFinite k G).ι
      apply (NatTrans.isIso_iff_isIso_app _).2
      rintro ⟨i⟩
      by_cases h : g = i
      · subst i
        exact ‹IsIso (E.map f)›
      · have := line_off k h
        have : Mono ((eval k i).map f) := (eval k i).map_mono f
        have : Epi ((eval k i).map f) := (ModuleCat.epi_iff_surjective _).2
          (fun y ↦ ⟨0, @Subsingleton.elim _ (line_off k h) _ _⟩)
        exact isIso_of_mono_of_epi ((eval k i).map f)

/-- Every endomorphism of the homogeneous line is multiplication by its value at one. -/
theorem line_scalars (g : G) : Function.Bijective (algebraMap k (End (line k g))) := by
  refine ⟨(algebraMap k _).injective, fun f ↦ ?_⟩
  let φ : (PLift (g = g) → k) →ₗ[k] (PLift (g = g) → k) := ((eval k g).map f.asHom).hom
  let one : PLift (g = g) → k := fun _ ↦ 1
  refine ⟨φ one ⟨rfl⟩, End.ext (hom_ext_to_line k ?_)⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext t
  change φ one ⟨rfl⟩ * x t = φ x t
  have hx : x = x t • one := by funext j; simp [one, Subsingleton.elim j t]
  conv_rhs => rw [hx, map_smul]
  exact mul_comm _ _

end CatLib.GradedVec
