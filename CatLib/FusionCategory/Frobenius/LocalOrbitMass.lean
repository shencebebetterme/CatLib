/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:52:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalDivisibility
public import CatLib.FusionCategory.Frobenius.LocalOrbitSummands

/-! # Computing the FP dimension of a subcategory from ambient simple labels

For E containing the internal end of J, sum over the original simple labels
whose representatives are summands of a translate of J by E.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096


attribute [local instance] ClosedSimpleClasses.fusionCategory
open scoped CatLib.SerreSubcategory

section
variable {M : Type*} [Category* M] [Abelian M] (P : ObjectProperty M) [P.IsSerreClass]
  (underlying : ∀ K : P.FullSubcategory, [Simple K] → Simple K.obj)

def supportedLabels : SimpleClass P.FullSubcategory ≃ {i : SimpleClass M // P i.rep} := by
  let (i : SimpleClass P.FullSubcategory) := underlying i.rep
  let f (i : SimpleClass P.FullSubcategory) : {i : SimpleClass M // P i.rep} :=
    ⟨SimpleClass.of i.rep.obj,P.prop_of_iso (SimpleClass.repOfIso i.rep.obj).symm i.rep.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j he
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp
      (congrArg Subtype.val he : SimpleClass.of i.rep.obj = SimpleClass.of j.rep.obj)
    simpa using SimpleClass.of_eq_iff.mpr ⟨P.isoMk (X := i.rep) (Y := j.rep) e⟩
  · rintro ⟨i,hi⟩
    let K : P.FullSubcategory := ⟨i.rep,hi⟩
    let : Simple K := @Functor.simple_of_simple_obj _ _ _ _ _ _ P.ι _ _ _ _ K
      (inferInstanceAs (Simple i.rep))
    refine ⟨SimpleClass.of K,Subtype.ext ?_⟩
    have e : (SimpleClass.of K).rep.obj ≅ i.rep := P.ι.mapIso (SimpleClass.repOfIso K)
    exact (SimpleClass.of_eq_iff.mpr ⟨e⟩).trans (SimpleClass.of_rep i)

include underlying in
theorem sum_supported [Fintype (SimpleClass P.FullSubcategory)] [Fintype (SimpleClass M)]
    {d : M → ℝ} (iso : ∀ {X Y}, (X ≅ Y) → d X = d Y) :
    mass (fun K : P.FullSubcategory => d K.obj) =
      ∑ i : SimpleClass M, if P i.rep then d i.rep ^ 2 else 0 := by
  rw [mass,← Finset.sum_filter]
  refine (Fintype.sum_equiv (supportedLabels P underlying) _ (fun i => d i.val.rep ^ 2) ?_).trans
    (Finset.sum_subtype _ (by simp) (fun i : SimpleClass M => d i.rep ^ 2)).symm
  intro i
  let := underlying i.rep
  exact congrArg (· ^ 2) (iso (SimpleClass.repOfIso i.rep.obj).symm)

end

variable {C M : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    [Fintype (SimpleClass C)] (E : ClosedSimpleClasses ℂ C)
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ Y : M, IsFiniteSemisimple Y)
    (norm : (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ)

include hd irr ss norm in
theorem fpDim_orbit (J : M) [Simple J] {H : C} (a : ModuleInternalHom C J J H)
    (mem : E.property H) :
    E.fpDim = ∑ i : SimpleClass M,
      if ∃ X : E.Category, Nonempty (Retract i.rep (X.obj ⊙ₗ J)) then d i.rep ^ 2 else 0 := by
  let := RestrictAction.action E.property.ι M
  let := restriction_linear (M := M) E
  let P := orbit E.Category J
  let := fullSubcategoryAction P (stable E.Category J)
  let := (stable E.Category J).linearModuleCategory ℂ
  obtain ⟨fin,sem,underlying⟩ := orbitStructure E.Category ss J
  let := SimpleClass.fintype ℂ P.FullSubcategory
  let : Nonempty (SimpleClass P.FullSubcategory) := ⟨SimpleClass.of (base E.Category J)⟩
  have ind := orbitIndecomposable E.Category ss J
  obtain ⟨t,⟨ht,nt⟩,_⟩ := existsUnique_moduleFPDimension ℂ ind sem
  have f := proposition10_1 E hd irr ss norm J a t ht nt
  refine (f.mass_eq.mp ((generated_le_iff E H).mpr mem)).symm.trans ?_
  refine (sum_supported P underlying (d := d) (fun e => hd.iso e (ss _))).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact if_congr (orbit_iff_retract E.Category ss J i.rep) rfl rfl

end CatLib.Frobenius.Local
