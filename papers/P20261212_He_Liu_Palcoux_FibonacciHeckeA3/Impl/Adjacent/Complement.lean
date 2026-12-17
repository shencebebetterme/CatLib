/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankTwo
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.FusionCategory.ModuleComponent
public import CatLib.TensorCategory.Module.RestrictAction
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-! # The rank-two complement of the six-object subcategory

Restrict right tensoring on the eight-object category along a tensor
functor from the exceptional category. Closure under quotients and
duality prevents the component of simple 6 from meeting the first six
simples. The nonintegral exceptional dimension excludes a singleton
component. No dominance hypothesis is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]

private theorem exceptional_not_one (e : Fin 7 ≃ SimpleClass C) (dims : Row.r2.Realizes e)
    {M : Type u} [Category.{0} M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    (ss : ∀ Y : M, IsFiniteSemisimple Y)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) :
    Nat.card (SimpleClass M) ≠ 1 := by
  intro one
  obtain ⟨m, unique⟩ := Nat.card_eq_one_iff_exists.mp one
  let : Nonempty (SimpleClass M) := ⟨m⟩
  let := SimpleClass.fintype ℂ M
  obtain ⟨d, ⟨hd, _⟩, _⟩ := existsUnique_moduleFPDimension ℂ irr ss
  let X := (e 1).rep
  let n := Module.finrank ℂ (X ⊙ₗ m.rep ⟶ m.rep)
  have q := Frobenius.Local.dim_sum hd ss (X ⊙ₗ m.rep)
  rw [Fintype.sum_eq_single m (fun i hi => False.elim (hi (unique i))), hd.action] at q
  have eq : (n : ℝ) = fusionFPDim ℂ X := mul_right_cancel₀ (hd.simple_pos m).ne' q
  have dim : fusionFPDim ℂ X = 1 + 3 * φ := (dims (1 : Fin 7)).trans (by
    change ((1 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * φ = _
    push_cast
    rfl)
  have pair := GoldenRatio.coeff_nat (a := n) (b := 0) (c := 1) (d := 3)
    (by simpa using eq.trans dim)
  omega

variable {D : Type u} [Category.{0} D] [FusionCategory ℂ D] [Fintype (SimpleClass D)]

omit [Fintype (SimpleClass D)] in
private theorem two_upper (g : Fin 8 ≃ SimpleClass D) (S : ClosedSimpleClasses ℂ D)
    (mem : ∀ i, S.mem (g i) ↔ i.val < 6) (O : Set (SimpleClass D))
    (avoid : ∀ i ∈ O, ¬ S.mem i) : Nat.card O ≤ 2 := by
  have low (i : O) : 6 ≤ (g.symm i.val).val := by
    by_contra! lt
    exact avoid i.val i.property (by simpa using (mem _).mpr lt)
  let f : O → Fin 2 := fun i => ⟨(g.symm i.val).val - 6, by omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    apply g.symm.injective
    apply Fin.ext
    have h : (g.symm i.val).val - 6 = (g.symm j.val).val - 6 := congrArg Fin.val eq
    have := low i
    have := low j
    omega
  exact (Nat.card_le_card_of_injective f inj).trans (by rw [Nat.card_fin])

/-- The orbit of either outside simple gives a rank-two module category
for the exceptional source of the given tensor functor. -/
theorem eight_complement (e : Fin 7 ≃ SimpleClass C) (dims : Row.r2.Realizes e)
    (g : Fin 8 ≃ SimpleClass D) (S : ClosedSimpleClasses ℂ D)
    (mem : ∀ i, S.mem (g i) ↔ i.val < 6)
    (F : C ⥤ S.Categoryᴹᵒᵖ) [F.Monoidal] [F.Additive] [F.Linear ℂ] :
    GoldenRatio.HasRankTwoModule C := by
  let := monoidalOppositeLeftAction D D
  let G := F ⋙ reversedFunctor S.property.ι
  let := RestrictAction.action G D
  let (X : C) : Projective X := FusionCategory.projective ℂ _
  let (Y : D) : (actionRight C Y).Additive :=
    inferInstanceAs (F ⋙ unmopFunctor S.Category ⋙ S.property.ι ⋙ tensorLeft Y).Additive
  let : LinearModuleCategory C D ℂ := {
    additive_left X := inferInstanceAs (tensorRight (F.obj X).unmop.obj).Additive
    linear_left X := inferInstanceAs ((tensorRight (F.obj X).unmop.obj).Linear ℂ)
    linear_right Y := inferInstanceAs ((F ⋙ unmopFunctor S.Category ⋙ S.property.ι ⋙ tensorLeft Y).Linear ℂ)
    leftExact_right Y := (exact_of_all_projective _).1
    rightExact_right Y := (exact_of_all_projective _).2 }
  let ss := IsMultifusionCategory.semisimple (k := ℂ) (C := D)
  let O := simpleActionOrbit C (g 6)
  have avoid (i : SimpleClass D) (hi : i ∈ O) (inside : S.mem i) : False := by
    obtain ⟨X,f,hf⟩ := simpleActionOrbit.symm ss hi
    have prop : S.property (X ⊙ₗ i.rep) := ObjectProperty.prop_tensor
      ((S.simple_rep i).mpr inside) (F.obj X).unmop.property
    exact (by decide : ¬ (6 : Fin 8).val < 6)
      ((mem _).mp ((S.simple_rep _).mp (S.property.prop_of_epi f prop)))
  let (j : SimpleClass D) : Projective j.rep := projective_of_semisimple ss _
  let M := simpleActionOrbit.Component (C := C) (g 6)
  let := simpleSupport.finiteAbelian O ℂ ss
  let := simpleActionOrbit.action (C := C) ss (g 6)
  let := simpleActionOrbit.linearModuleCategory ℂ (V := C) ss (g 6)
  have sm : ∀ Y : M, IsFiniteSemisimple Y := simpleSupport.semisimple O ss
  have irr := simpleActionOrbit.indecomposable (C := C) ss (g 6)
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, sm, irr, ?_⟩
  have upper : Nat.card (SimpleClass M) ≤ 2 :=
    (Nat.card_congr (simpleSupport.simpleEquiv O)).le.trans (two_upper g S mem O avoid)
  let : Nonempty (SimpleClass M) := simpleActionOrbit.nonempty_simples (C := C) (g 6)
  let : Finite (SimpleClass M) := FiniteAbelianCategory.finite_simples (C := M) (k := ℂ)
  have pos : 0 < Nat.card (SimpleClass M) := Nat.card_pos
  have ne : Nat.card (SimpleClass M) ≠ 1 := exceptional_not_one e dims sm irr
  omega

end CatLib.MoritaClassification.HeckeCenter
