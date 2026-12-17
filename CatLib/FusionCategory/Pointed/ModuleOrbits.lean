/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:11:39 +08:00
-/
module

public import CatLib.FusionCategory.ModuleSupport
public import CatLib.Models.GradedVec.Twist
public import CatLib.TensorCategory.Module.InvertibleAction

/-! # Orbits of simple objects in a module category over Vec_G^ω

The homogeneous lines act on simples by g · [m] = [k_g · m].
Indecomposability is equivalent to transitivity in the semisimple case.
See EGNO, *Tensor Categories*, §7.4.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
universe u
variable {k G : Type u} [Field k] [Group G] (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)
local notation "T" => TwistedGradedVec ω hω
variable (M : Type*) [Category* M] [Abelian M] [MonoidalLeftAction (TwistedGradedVec ω hω) M]
/-- The twisted degree-g line k_g. -/
def homogeneousLine (g : G) : T := GradedVec.line k g
local notation "L" => homogeneousLine ω hω

/-- The G-action on simple classes of a Vec_G^ω-module category sends [m] to [k_g · m]. -/
@[instance_reducible] def simpleAction : MulAction G (SimpleClass M) :=
  groupFamilySimpleAction (C := T) M L (lineUnitIso ω hω) (GradedVec.lineTensorIso k)

/-- The representative of g • i is isomorphic to the action of the homogeneous line k_g. -/
def simpleActionRep (g : G) (i : SimpleClass M) :
    letI := simpleAction ω hω M
    (g • i).rep ≅ L g ⊙ₗ i.rep :=
  groupFamilySimpleActionRep (C := T) M L (lineUnitIso ω hω) (GradedVec.lineTensorIso k) g i

variable (ss : ∀ m : M, IsFiniteSemisimple m)
include ss in
/-- An indecomposable semisimple Vec_G^ω-module category has a transitive G-set
of simples. Conversely, transitivity forces every nonempty stable support to be all simples. -/
theorem indecomposable_iff_pretransitive [rightAdd : ∀ m : M, (actionRight (TwistedGradedVec ω hω) m).Additive] :
    letI := simpleAction ω hω M
    IsIndecomposableSemisimpleAction (C := T) (M := M) ↔ MulAction.IsPretransitive G (SimpleClass M) := by
  let := simpleAction ω hω M
  constructor
  · intro irr
    constructor
    intro i j
    obtain ⟨X, f, ef⟩ := irr.exists_translate_epi ss i j
    let F := actionRight T i.rep
    let : F.Additive := rightAdd i.rep
    change F.obj X ⟶ j.rep at f
    let : Epi f := ef
    by_contra! miss
    apply id_nonzero j.rep
    apply (cancel_epi f).mp
    rw [Category.comp_id, comp_zero]
    apply Semisimple.map_ext_simple (C := T) F (show IsFiniteSemisimple X from GradedVec.semisimple k X)
    intro a t
    rw [comp_zero]
    obtain ⟨g, ⟨q⟩⟩ := @GradedVec.line_iso_simple k _ G a.rep a.simple_rep
    let q' : L g ≅ a.rep := q
    let e := simpleActionRep ω hω M g i ≪≫ F.mapIso q'
    apply (cancel_epi e.hom).mp
    rw [comp_zero]
    by_contra ne
    let := isIso_of_hom_simple ne
    apply miss g
    simpa using SimpleClass.of_eq_iff.mpr ⟨asIso (e.hom ≫ F.map t ≫ f)⟩
  · intro trans S hs closed j
    obtain ⟨i, hi⟩ := hs
    obtain ⟨g, hg⟩ := trans.exists_smul_eq i j
    have stable : IsStableSimpleSupport (C := T) S := closed
    let e := simpleActionRep ω hω M g i
    have mem := stable.of_nonzero ss hi (L g) e.hom (fun z => Simple.not_isZero _ (IsZero.of_mono_eq_zero _ z))
    exact hg ▸ mem

end CatLib.TwistedGradedVec
