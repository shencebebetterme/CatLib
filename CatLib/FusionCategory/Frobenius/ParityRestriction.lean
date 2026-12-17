/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:02:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityModule

/-! # The restricted exchange construction for module internal ends -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ModuleLink
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter BlockMorita LocalTrace LocalBlock
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion Local.diagonalPreadditive ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {A C M : Type 1} [Category.{0} A] [Category.{0} C] [Category.{0} M]
    [MultifusionCategory ℂ A] [FusionCategory ℂ C] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [FiniteAbelianCategory ℂ M]
    {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    (L : ModuleLink C M u v)


variable [Fintype (SimpleClass C)] (E : ClosedSimpleClasses ℂ C)

omit [Simple V] [FiniteAbelianCategory ℂ M] in
theorem diagonal_mass :
    restrictedDimension u u (LocalTrace.diagonal L E.property) = E.categoricalDim := by
  let := L.baseMonoidal
  let := L.baseLinear
  let := SimpleClass.fintype ℂ (Block u u)
  let : L.base.functor.Additive := Functor.additive_of_preserves_binary_products _
  let q := SimpleClass.equivOfEquivalence L.base
  let t (i : SimpleClass (Block u u)) : i.rep.obj ≅ (doubleDual A).obj i.rep.obj :=
    (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) i.rep.obj).some
  rw [restricted_sum u u _ (diagonal_supported L _) t,
    E.categoricalDim_eq_sum (simpleDoubleDualIso ℂ), ← Finset.sum_subtype _
      (by simp : ∀ i, i ∈ Finset.univ.filter E.mem ↔ E.mem i)
      (fun i => squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i)), Finset.sum_filter]
  symm
  refine Fintype.sum_equiv q _ _ fun i => ?_
  let e : (q i).rep ≅ L.base.functor.obj i.rep := SimpleClass.mapRepIso L.base.functor i
  refine if_congr ?_ ?_ rfl
  · rw [← E.simple_rep,← diagonal_iff L E.property i.rep]
    let f := (block u u).ι.mapIso e
    exact ⟨(LocalTrace.diagonal L E.property).prop_of_retract (Retract.ofIso f),
      (LocalTrace.diagonal L E.property).prop_of_retract (Retract.ofIso f.symm)⟩
  · let := simple_obj L.base.functor i.rep
    let m := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ))
      (L.base.functor.obj i.rep)).some
    let s := simpleDoubleDualIso ℂ (q i)
    exact (squaredNormOfIso_map ℂ L.base.functor (simpleDoubleDualIso ℂ i) m).symm.trans
      ((squaredNormOfIso_congr ℂ e s m).symm.trans (diagonal_norm _ s (t (q i))))

variable [LinearModuleCategory C M ℂ] {J : M} [Simple J] {H : C}

omit [Simple V] in
theorem restricted (a : ModuleInternalHom C J J H) (mem : E.property H) :
    Exchange.OrbitData u v (L.image J) (LocalTrace.diagonal L E.property) where
  hj := L.image_block J
  he := diagonal_supported L _
  one := diagonal_unit L _
  mem := diagonal_end L a mem
  dual {W} h := by
    obtain ⟨X,hx,⟨r⟩⟩ := h
    let := L.baseMonoidal
    let B := L.base.functor.obj X
    let b : Retract (Wᘁ : A) (B.objᘁ : A) :=
      ⟨r.rᘁ,r.iᘁ,by rw [← comp_rightAdjointMate,r.retract,rightAdjointMate_id]⟩
    let e := rightDualIso (diagonalPairing (X := B) (Y := opposite B)
      (HasRightDual.exact (X := B.obj))) (mapExactPairing L.base.functor X (Xᘁ : C))
    exact ⟨Xᘁ,(E.isTensor.dual hx).2,⟨b.trans (Retract.ofIso ((block u u).ι.mapIso e))⟩⟩

theorem local_divides (global : ∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T],
    Divisibility T) (a : ModuleInternalHom C J J H) (mem : E.property H) :
    IsIntegral ℤ (E.categoricalDim ^ 2 / L.squaredNorm J) := by
  let := L.image_simple J
  let s := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) (L.image J)).some
  rw [L.squaredNorm_eq J s,← L.diagonal_mass E]
  exact (L.restricted E a mem).divides global s

open External
variable [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m)
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    (n : Local.mass d = fusionGlobalFPDim (C := C) ℂ)

include irr ss hd n in
theorem corollary10_2_of_references (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) (a : ModuleInternalHom C J J H) :
    IsIntegral ℤ ((Local.generated H).categoricalDim ^ 2 / L.squaredNorm J) ∧
    (StrongFrobenius (Local.generated H).Category →
      IsIntegral ℤ ((Local.generated H).fpDim / d J)) :=
  ⟨L.local_divides _ (Palcoux.divisibility_of_references eg pure sec inj)
    a (Local.mem_generated H),Local.corollary10_2_fp hd irr ss n J a⟩

end CatLib.Frobenius.ModuleLink
