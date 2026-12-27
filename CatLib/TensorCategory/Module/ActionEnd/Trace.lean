/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:16:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.ClassFunctions
public import CatLib.TensorCategory.Module.ActionEnd.Projection
public import CatLib.TensorCategory.Module.GrothendieckAction

/-! # Characters from the internal trace of a pivotal module category -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

open FusionCenter
variable [FiniteAbelianCategory k M]

/-- Trace data in generalized elements. The functional on [m,m] takes a
parameterized map T ⊙ m → m to a map T → 𝟙. Nondegeneracy tests morphisms
against all such parameters. -/
structure InternalTrace (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] where
  tr (m : M) (T : C) : (T ⊙ₗ m ⟶ m) →ₗ[k] (T ⟶ 𝟙_ C)
  natural {T U : C} (f : T ⟶ U) (m : M) (g : U ⊙ₗ m ⟶ m) :
    f ≫ tr m U g = tr m T (f ⊵ₗ m ≫ g)
  cyclic {m n : M} (u : m ⟶ n) {T : C} (g : T ⊙ₗ n ⟶ m) :
    tr n T (g ≫ u) = tr m T ((actionLeft M T).map u ≫ g)
  separates {m n : M} (u : m ⟶ n) (hu : u ≠ 0) :
    ∃ (T : C) (g : T ⊙ₗ n ⟶ m), tr n T (g ≫ u) ≠ 0

def identity (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteMultitensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] : RightExactLinearFunctor k M M :=
  (forgetModule k C M).obj (𝟙_ _)

namespace InternalTrace
variable (t : InternalTrace k C M)
local notation "A" => Sigma.fst (adjoint k C M)

/-- Definition 5.8, with the counit in place of its internal transpose. -/
def character (m : M) : ClassFunctions k C M :=
  t.tr m A (((adj k C M).counit.app (identity k C M)).hom.app m)

theorem character_comp {T : C} (v : T ⟶ A) (m : M) :
    v ≫ t.character m = t.tr m T ((homEquiv k (adj k C M) T (identity k C M) v).app m) :=
  t.natural v m _

theorem eq_projection {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n)) (m : M) :
    t.character m = projection h (adj k C M) (identity k C M) m ≫
      t.tr m (H m m) (h m m).eval := by
  erw [t.natural]
  let g := ((adj k C M).counit.app (identity k C M)).hom.app m
  have e := (ModuleInternalHom.actingHomEquiv (h m m) A).apply_symm_apply g
  erw [(h m m).homEquiv_eq] at e
  exact congrArg (t.tr m A) e.symm

theorem character_iso {m n : M} (e : m ≅ n) : t.character m = t.character n := by
  let d : actionLeft M A ⟶ 𝟭 M := ((adj k C M).counit.app (identity k C M)).hom
  have h := t.cyclic e.hom (d.app n ≫ e.inv)
  erw [assoc, e.inv_hom_id, comp_id, ← assoc, d.naturality] at h
  change t.character n = t.tr m A ((d.app m ≫ e.hom) ≫ e.inv) at h
  erw [assoc, e.hom_inv_id, comp_id] at h
  exact h.symm

omit [FiniteAbelianCategory k M] in
/-- Split the sequence after acting by a projective parameter and use
cyclicity separately on the two summands. -/
theorem tr_shortExact (ex : IsExactModuleAction C M) {T : C} [hT : Projective T]
    (d : actionLeft M T ⟶ 𝟭 M) (S : ShortComplex M) (hs : S.ShortExact) :
    t.tr S.X₂ T (d.app S.X₂) =
      t.tr S.X₁ T (d.app S.X₁) + t.tr S.X₃ T (d.app S.X₃) := by
  let F := actionLeft M T
  obtain ⟨_,_⟩ := actionLeft_exact (M := M) T
  let : Projective (S.map F).X₃ := ex T hT S.X₃
  let s := (hs.map_of_exact F).splittingOfProjective
  let r : F.obj S.X₂ ⟶ F.obj S.X₁ := s.r
  let u : F.obj S.X₃ ⟶ F.obj S.X₂ := s.s
  have first : F.map S.f ≫ r = 𝟙 _ := s.f_r
  have last : u ≫ F.map S.g = 𝟙 _ := s.s_g
  have dec : r ≫ F.map S.f + F.map S.g ≫ u = 𝟙 _ := s.id
  have h₁ : F.map S.f ≫ d.app S.X₂ = d.app S.X₁ ≫ S.f := d.naturality S.f
  have h₃ : d.app S.X₂ ≫ S.g = F.map S.g ≫ d.app S.X₃ := (d.naturality S.g).symm
  have e := congrArg (fun z : F.obj S.X₂ ⟶ F.obj S.X₂ => t.tr S.X₂ T (z ≫ d.app S.X₂)) dec
  erw [id_comp, Preadditive.add_comp, map_add, assoc, h₁, ← assoc, t.cyclic,
    ← assoc, first, id_comp, assoc, ← t.cyclic, assoc, h₃, ← assoc, last, id_comp] at e
  exact e.symm

/-- Lemma 5.10. -/
theorem character_shortExact (ex : IsExactModuleAction C M) (S : ShortComplex M)
    (hs : S.ShortExact) : t.character S.X₂ = t.character S.X₁ + t.character S.X₃ := by
  obtain ⟨P⟩ := EnoughProjectives.presentation A
  apply (cancel_epi P.f).mp
  erw [Preadditive.comp_add, character_comp, character_comp, character_comp]
  exact t.tr_shortExact ex _ S hs

end InternalTrace

end CatLib.ActionEnd
