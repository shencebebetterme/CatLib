/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:34:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Operations

/-! # Evaluation of the algebra of natural operations on simple objects -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category MonObj
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [FiniteAbelianCategory k M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    [FiniteAbelianCategory k N]
    {R : Mon C} (a : NaturalAction R M) (b : NaturalAction R N)

namespace NaturalAction

/-- Interpolate arbitrary operations with projective parameter on the
simple representatives, simultaneously. -/
def Interpolates : Prop :=
  ∀ (T : C) [Projective T] (v : ∀ i : SimpleClass M, T ⊙ₗ i.rep ⟶ i.rep),
    ∃ f : T ⟶ R.X, ∀ i, a.eval f i.rep = v i

omit [FiniteAbelianCategory k M] [LinearModuleCategory C M k] [Linear k M] in
theorem detects_restrict (d : a.DetectsZero) {S : Mon C} (i : S ≅ R) :
    (a.restrict i.hom).DetectsZero := by
  intro T f h
  have z := d (f ≫ i.hom.hom) fun m => (a.eval_restrict _ _ m).symm.trans (h m)
  exact (cancel_mono i.hom.hom).mp (z.trans zero_comp.symm)

omit [FiniteAbelianCategory k M] [LinearModuleCategory C M k] [Linear k M] in
theorem interpolates_restrict (d : a.Interpolates) {S : Mon C} (i : S ≅ R) :
    (a.restrict i.hom).Interpolates := by
  intro T _ v
  obtain ⟨f,h⟩ := d T v
  refine ⟨f ≫ i.inv.hom,fun j => ?_⟩
  rw [eval_restrict,assoc,show i.inv.hom ≫ i.hom.hom = 𝟙 _ from
    congrArg Mon.Hom.hom i.inv_hom_id,comp_id,h]

end NaturalAction

theorem operations_eval {T : C} (f : T ⟶ (underlying k C M).X) (m : M) :
    (operations k C M).eval f m =
      (homEquiv k (adj k C M) T (identity k C M) f).app m := by
  exact congrArg (f ⊵ₗ m ≫ ·) (counit_app k C M m)

theorem operations_detect (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteMultitensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] :
    (operations k C M).DetectsZero := by
  intro T f h
  apply (homEquiv k (adj k C M) T (identity k C M)).injective
  rw [map_zero]
  exact NatTrans.ext (funext fun m => (operations_eval f m).symm.trans (h m))

theorem operations_interpolate [IsAlgClosed k] (ex : IsExactModuleAction C M) :
    (operations k C M).Interpolates := by
  intro T _ v
  obtain ⟨f,h⟩ := InternalTrace.simpleValues ex (split_of_isAlgClosed M k) T v
  exact ⟨f,fun i => (operations_eval f i.rep).trans (h i)⟩


namespace NaturalAction
open ModuleInternalHom

omit [FiniteAbelianCategory k M] [LinearModuleCategory C M k] [Linear k M] in
theorem toEnd_epi (d : a.Interpolates) (i : SimpleClass M)
    {X : C} (h : ModuleInternalHom C i.rep i.rep X) : Epi (a.toEnd h).hom := by
  obtain ⟨P⟩ := EnoughProjectives.presentation X
  let v : ∀ j : SimpleClass M, P.p ⊙ₗ j.rep ⟶ j.rep :=
    Function.update (fun _ => 0) i (h.homEquiv P.f)
  obtain ⟨f,hf⟩ := d P.p v
  have w : f ≫ (a.toEnd h).hom = P.f := by
    apply h.homEquiv.injective
    exact (a.toEnd_eval h f).trans ((hf i).trans (Function.update_self ..))
  exact epi_of_epi_fac w

omit [FiniteAbelianCategory k M] in
theorem eq_of_below (d : a.Interpolates) {i j : SimpleClass M}
    (s : a.Below a i.rep j.rep) : i = j := by
  by_contra u
  obtain ⟨P⟩ := EnoughProjectives.presentation (𝟙_ C)
  let p := (P.f ⊵ₗ j.rep) ≫ (λₗ[C] j.rep).hom
  have e : Epi p := by
    change Epi ((actionRight C j.rep).map P.f ≫ _)
    infer_instance
  let v : ∀ r : SimpleClass M, P.p ⊙ₗ r.rep ⟶ r.rep :=
    Function.update (fun _ => 0) j p
  obtain ⟨f,hf⟩ := d P.p v
  have z := s P.p f ((hf i).trans (Function.update_of_ne u _ _))
  have y : p = 0 := ((hf j).trans (Function.update_self ..)).symm.trans z
  apply id_nonzero j.rep
  apply (cancel_epi p).mp
  rw [comp_id,comp_zero,y]

omit [FiniteAbelianCategory k N] in
theorem exists_rep_below (d : a.DetectsZero) (n : N) [Simple n] :
    ∃ i : SimpleClass M, a.Below b i.rep n := by
  obtain ⟨m,sm,w⟩ := a.exists_below b d n
  refine ⟨SimpleClass.of m,fun T f z => w T f ?_⟩
  let e := SimpleClass.repOfIso m
  apply (cancel_epi ((actionLeft M T).map e.hom)).mp
  rw [comp_zero]
  exact (a.natural f e.hom).trans (by rw [z,zero_comp])

/-- Match a simple in the second category to a simple in the first
with the same annihilator. -/
theorem match_simple (x : a.DetectsZero) (y : b.DetectsZero)
    (d : b.Interpolates) (j : SimpleClass N) :
    ∃ i : SimpleClass M, a.Below b i.rep j.rep ∧ b.Below a j.rep i.rep := by
  obtain ⟨i,u⟩ := a.exists_rep_below b x j.rep
  obtain ⟨r,v⟩ := b.exists_rep_below a y i.rep
  have eq : r = j := b.eq_of_below d (fun T f z => u T f (v T f z))
  subst r
  exact ⟨i,u,v⟩

end NaturalAction

end CatLib.ActionEnd
