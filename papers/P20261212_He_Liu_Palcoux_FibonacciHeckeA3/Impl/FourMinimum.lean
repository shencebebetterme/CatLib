/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FourExistence
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Two

/-! # Detecting the two shadings by the minimum weight

The existence of a functor of the prescribed scale is independent
of the labels, the representative of a module category and a simultaneous
change of the acting category. This allows the columns argument to
detect twisting on actual equivalence classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Actions HeckeRules SemisimpleModuleModel RightExactModuleFunctor Frobenius.Local
open scoped goldenRatio MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts mixedFusion mixedAbelian mixedLinear mixedFinite
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (M N P : SemisimpleModuleModel.{u} ℂ C)
local notation "K" => RightExactModuleFunctor C M.carrier N.carrier ℂ
local notation "D" => (DualModuleCategory C M.carrier ℂ)ᴹᵒᵖ
local instance minRigid : RigidCategory D := (mixedFusion M).rigid

namespace MixedFour

def Minimum : Prop :=
  ∃ F : K, ∀ m, mixedWeight N (F.obj.toFunctor.obj m) =
    Real.sqrt 2 * (1 + φ) * mixedWeight M m

theorem weight_equiv (E : ModuleEquivalence C M.carrier N.carrier) (m : M.carrier) :
    mixedWeight N (E.toFunctor.obj m) = mixedWeight M m := by
  let := finite_model M
  let := finite_model N
  let := M.nonzero
  let := SimpleClass.fintype ℂ M.carrier
  let := SimpleClass.fintype ℂ N.carrier
  let : E.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let e := SimpleClass.equivOfEquivalence E.toFunctor.asEquivalence
  obtain ⟨d,n⟩ := mixedWeight_spec N
  have eq (i : SimpleClass M.carrier) :
      mixedWeight N (E.toFunctor.obj i.rep) = mixedWeight N (e i).rep :=
    d.iso (SimpleClass.mapRepIso E.toFunctor i).symm (N.semisimple _)
  apply congrFun (f := fun y => mixedWeight N (E.toFunctor.obj y))
  refine (existsUnique_moduleFPDimension ℂ M.indecomposable M.semisimple).unique
    ⟨⟨fun i => (eq i).symm ▸ d.simple_pos (e i), ?_, ?_⟩, ?_⟩ (mixedWeight_spec M)
  · intro Y n V a
    exact d.sum (E.toFunctor.mapIso a ≪≫ E.toFunctor.mapBiproduct _)
  · intro X y
    exact (d.iso (Functor.LeftLinear.μₗIso E.toFunctor X y).symm (N.semisimple _)).trans
      (d.action _ _)
  · simp_rw [eq]
    exact (e.sum_comp (fun i => mixedWeight N i.rep ^ 2)).trans n

variable {M N P}
theorem Minimum.transport (h : Minimum M N) (eq : moduleClass N = moduleClass P) :
    Minimum M P := by
  obtain ⟨E⟩ := moduleClass_eq.mp eq
  obtain ⟨F,hf⟩ := h
  let : E.toFunctor.Linear ℂ := ModuleFunctor.linearOfAction ℂ E.toModuleFunctor
  let T : RightExactModuleFunctor C N.carrier P.carrier ℂ :=
    ⟨E.toModuleFunctor,ModuleFunctor.equiv_rightExactLinear ℂ E⟩
  exact ⟨(postcompose M.carrier T).obj F, fun m =>
    (weight_equiv N P E (F.obj.toFunctor.obj m)).trans (hf m)⟩

variable (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] [F.Linear ℂ] [F.Additive]

theorem weight_restrict (M : SemisimpleModuleModel.{u} ℂ C) :
    mixedWeight (M.restrict F) = mixedWeight M := by
  let := finite_model M
  let := M.nonzero
  let := SimpleClass.fintype ℂ M.carrier
  let := finite_model (M.restrict F)
  let := (M.restrict F).nonzero
  let : Fintype (SimpleClass (M.restrict F).carrier) := SimpleClass.fintype ℂ M.carrier
  obtain ⟨d,n⟩ := mixedWeight_spec M
  refine (existsUnique_moduleFPDimension ℂ (M.restrict F).indecomposable
    (M.restrict F).semisimple).unique (mixedWeight_spec _) ⟨⟨d.simple_pos, d.sum, ?_⟩, n⟩
  intro X m
  exact (d.action (F.obj X) m).trans (congrArg (· * mixedWeight M m)
    (fusionFPDim_map ℂ F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm X))

theorem minimum_restrict_iff : Minimum (M.restrict F) (N.restrict F) ↔ Minimum M N := by
  unfold Minimum
  rw [weight_restrict, weight_restrict]
  constructor
  · rintro ⟨G,h⟩
    exact ⟨⟨RestrictAction.extend (M := M.carrier) (N := N.carrier) F G.obj, G.property⟩,h⟩
  · rintro ⟨G,h⟩
    exact ⟨⟨RestrictAction.restrict (M := M.carrier) (N := N.carrier) F G.obj,G.property⟩,h⟩

end MixedFour
namespace MixedFour
variable {M N P} {H : HeckeRules C} {e : Fin 7 ≃ SimpleClass (DualModuleCategory C M.carrier ℂ)ᴹᵒᵖ}
    [Fintype (SimpleClass (RightExactModuleFunctor C M.carrier N.carrier ℂ))]

theorem scaled (hm : H.Lifts M .r2) (hn : H.Lifts N .r4) (e : Fin 7 ≃ SimpleClass D) :
    ∃ A : MixedTwo.Scaled e K 2, ∀ (F : K) (m : M.carrier),
      mixedWeight N (F.obj.toFunctor.obj m) = A.d F * mixedWeight M m := by
  obtain ⟨ss,_,irr⟩ := mixedSemisimple M N
  obtain ⟨d,hd,norm,eval,p,hp⟩ := H.mixed_four hm hn
  exact ⟨⟨by decide, ss, irr, d, hd, norm, p, by simpa using hp⟩,eval⟩

theorem six (h : HeckeCenter C) (hm : H.Lifts M .r2) (hn : H.Lifts N .r4) :
    Fintype.card (SimpleClass K) = 6 := by
  rw [← Nat.card_eq_fintype_card, h.mixed]
  exact (h.partner M).fixed.overlap_two_four (h.partner N).fixed
    ((h.heckeRank_partner H M).trans hm.natCard) ((h.heckeRank_partner H N).trans hn.natCard)

variable (R : MixedTwo.Rules e) (A : MixedTwo.Scaled e (RightExactModuleFunctor C M.carrier N.carrier ℂ) 2)
    (c : Fintype.card (SimpleClass (RightExactModuleFunctor C M.carrier N.carrier ℂ)) = 6)
    (eval : ∀ (F : (RightExactModuleFunctor C M.carrier N.carrier ℂ)) (m : M.carrier),
      mixedWeight N (F.obj.toFunctor.obj m) = A.d F * mixedWeight M m)

include eval in
theorem coordinates (F : K) (x y : ℕ)
    (scale : ∀ m, mixedWeight N (F.obj.toFunctor.obj m) =
      Real.sqrt 2 * (x + y * φ) * mixedWeight M m) :
    ∃ f : SimpleClass K → ℕ, ∑ i, f i * (A.p i).1 = x ∧ ∑ i, f i * (A.p i).2 = y := by
  let := finite_model M
  let := SimpleClass.fintype ℂ M.carrier
  let m := Classical.choice M.nonzero
  let f (i : SimpleClass K) := Module.finrank ℂ (F ⟶ i.rep)
  have eq := (dim_sum A.hd A.ss F).trans
    (mul_right_cancel₀ ((mixedWeight_spec M).1.simple_pos m).ne'
      ((eval F m.rep).symm.trans (scale m.rep)))
  have val (i : SimpleClass K) :
      (f i : ℝ) * A.d i.rep = Real.sqrt 2 *
        ((f i : ℝ) * (A.p i).1 + (f i : ℝ) * (A.p i).2 * φ) := by
    rw [A.value]
    push_cast
    ring
  change (∑ i, (f i : ℝ) * A.d i.rep) = _ at eq
  simp_rw [val, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul] at eq
  refine ⟨f, GoldenRatio.coeff_nat ?_⟩
  push_cast
  exact mul_left_cancel₀ (by positivity : Real.sqrt 2 ≠ 0) eq

include eval in
theorem minimum_iff : Minimum M N ↔ (columns R A c).HasMinimum := by
  constructor
  · rintro ⟨F,hf⟩
    obtain ⟨f,_,y⟩ := coordinates A eval F 1 1 (by simpa using hf)
    by_contra bad
    have z := congrArg (Nat.cast : ℕ → ZMod 3) y
    have zero (i) : ((A.p i).2 : ZMod 3) = 0 := (columns R A c).zero bad i
    simp [zero] at z
  · rintro ⟨i,ha,hb⟩
    change (A.p i).1 = 1 at ha
    change (A.p i).2 = 1 at hb
    exact ⟨i.rep, fun m => by simpa [A.value,ha,hb] using eval i.rep m⟩

local notation "L" => RightExactModuleFunctor C P.carrier N.carrier ℂ
local notation "B" => (DualModuleCategory C P.carrier ℂ)ᴹᵒᵖ

include eval in
theorem related [Fintype (SimpleClass L)] {g : Fin 7 ≃ SimpleClass B}
    (S : MixedTwo.Rules g) (T : MixedTwo.Scaled g L 2) (b : Fintype.card (SimpleClass L) = 6)
    (ev : ∀ (F : L) (m : P.carrier),
      mixedWeight N (F.obj.toFunctor.obj m) = T.d F * mixedWeight P m)
    (G : RightExactModuleFunctor C P.carrier M.carrier ℂ)
    (hg : ∀ m, mixedWeight M (G.obj.toFunctor.obj m) = (1 + φ) * mixedWeight P m) :
    (columns R A c).Related (columns S T b) := by
  intro i
  refine coordinates T ev ((postcompose P.carrier i.rep).obj G)
    ((A.p i).1 + (A.p i).2) ((A.p i).1 + 2 * (A.p i).2) ?_
  intro m
  change mixedWeight N (i.rep.obj.toFunctor.obj (G.obj.toFunctor.obj m)) = _
  rw [eval, hg, A.value]
  push_cast
  linear_combination Real.sqrt 2 * ((A.p i).2 : ℝ) * mixedWeight P m * Real.goldenRatio_sq

end MixedFour
end CatLib.MoritaClassification
