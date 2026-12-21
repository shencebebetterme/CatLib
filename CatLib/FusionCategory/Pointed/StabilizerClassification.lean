/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 12:11:28 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.StabilizerBasis

/-! # Gelaki–Naidu, Theorem 5.1 with the specified operators

The classification now uses the displayed multiplier (1) and the
actual translations (2) on each homogeneous component.
-/

@[expose] public section
noncomputable section
namespace CatLib.GelakiNaidu
open CategoryTheory MonoidalCategory Limits GradedVec GradedVec.SubgroupAlgebra
open GroupTheoreticalCategory TwistedGradedVec TwistedGradedVec.SubgroupDatum
open GroupIndicator MonoidalLeftAction
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
    {hω : IsAssociatorCocycle ω} {P : SubgroupDatum hω} (g : G)
local notation "T" => TwistedGradedVec ω hω
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "S" => stabilizerAt P.H g
local notation "M" => RightModules P.alg.X
local notation "W" => LeftActionModules (RightModules P.alg.X) P.alg.X
local notation "V" => Functor.obj (Monad.free (rightModuleMonad P.alg.X)) (L g)
local notation "J" => leftActionMonad (RightModules P.alg.X) P.alg.X
local notation "I" => Functor.obj (Monad.free (J)) (V)
local notation "E" => Bimodule.actionModuleEquivalence P.alg P.alg

attribute [local instance] preservesLeft
open DoubleCosetSupport
variable [IsAlgClosed k] [CharZero k]
local notation "D" => GroupTheoreticalCategory hω P.H P.ψ P.law
local notation "e" => SimpleClass.equivOfEquivalence (E)
local notation "ev" => evaluationEquiv (hω := hω) (hψ := P.law) g

theorem evaluation_label (s : S) (i : SimpleClass D) (f : I ⟶ ((e) i).rep) :
    (ev) i (operator g s ≫ f) = stabilizerAction i.rep g s ((ev) i f) := by
  let Y := (E).functor.obj i.rep
  let m := (SimpleClass.mapRepIso (E).functor i).hom
  have w (t : I ⟶ ((e) i).rep) : (ev) i t = evaluation g Y (t ≫ m) := by
    change evaluation g Y ((𝟙 (I) ≫ t) ≫ m) = _
    rw [Category.id_comp]
  rw [w,w,Category.assoc,evaluation_operator]
  rfl

/-- The irreducible representations of the opposite stabilizer with the
multiplier (1) are precisely the nonzero fibres, with the action (2). -/
theorem simple_classification (n : IsNormalizedAssociator ω) (u : P.ψ 1 1 = 1) :
    ∃ r : ∀ i : SimpleClass D,
        ProjectiveRightAction (scalar P g) (i.rep.X.obj.obj ⟨g⟩),
      (∀ i s v, (r i).act s v = stabilizerAction i.rep g s.unop v) ∧
      (∀ i, (r i).Irreducible ↔ degree i = DoubleCoset.mk P.H P.H g) ∧
      ∀ (Y : Type u) [AddCommGroup Y] [Module k Y] (t : ProjectiveRightAction (scalar P g) Y),
        t.Irreducible → ∃! i, Nonempty ((r i).IntertwiningEquiv t) := by
  obtain ⟨b,hb⟩ := exists_explicit_basis g n u
  let := RightModules.finiteAbelian_of_separable k P.alg.X (separable hω P.H P.ψ P.law)
  let ss := LeftActionModules.semisimple M P.alg.X k (separable hω P.H P.ψ P.law)
    (semisimple_indecomposable hω P.H P.ψ P.law).1
  let r (i : SimpleClass D) := (b.representation ((e) i).rep).transport ((ev) i)
  let d (i : SimpleClass D) := (b.representation ((e) i).rep).transportEquiv ((ev) i)
  refine ⟨r,?_,fun i => Iff.trans ?_ (degree_iff i g).symm,?_⟩
  · intro i s v
    change (ev) i ((b.representation _).act s (((ev) i).symm v)) = _
    rw [ProjectiveEndBasis.act_apply,hb,evaluation_label,LinearEquiv.apply_symm_apply]
  · refine ⟨fun h => h.1,fun nz => ?_⟩
    let := projective_of_semisimple ss ((e) i).rep
    exact (d i).symm.irreducible (b.irreducible (((ev) i).toEquiv.nontrivial_congr.mpr nz))
  · intro Y _ _ t irr
    obtain ⟨j,hj,uniq⟩ := b.existsUnique_label t (ss _) (fun X _ => projective_of_semisimple ss X) irr
    obtain ⟨i,rfl⟩ := (e).surjective j
    exact ⟨i,⟨(d i).symm.trans hj.some⟩,fun l hl =>
      (e).injective (uniq ((e) l) ⟨(d l).trans hl.some⟩)⟩

end CatLib.GelakiNaidu
