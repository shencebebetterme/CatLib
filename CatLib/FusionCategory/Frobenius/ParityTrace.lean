/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:50:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityOrbit

/-! # The odd simple and the neutral trace calculation in the restricted product -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Exchange
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {D : Cut ℂ A}
local notation "L" => LinearTensorProduct ℂ A A
local notation "P" => Pair D

open BlockMorita LocalBlock LocalTrace
variable {U V J : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    {E : ObjectProperty A} [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E]

namespace OrbitData
variable [Simple J] (d : OrbitData u v J E)
local notation "B" => d.admissible.Total
local notation "I" => d.admissible.incl
local notation "H" => Pair d.cut
local notation "M" => orbit E J
local notation "N" => rightOrbit (Jᘁ : A) E
local notation "F" => rightOrbit (Jᘁ : A) (orbit E J)

open Functor.LaxMonoidal Functor.OplaxMonoidal

theorem map_trace {X Y : H} (a : ExactPairing X Y) (b : ExactPairing Y X)
    {z : ℂ} (h : a.coevaluation' ≫ b.evaluation' = z • 𝟙 _) :
    pairingTrace ℂ (mapExactPairing I X Y) (mapExactPairing I Y X) = z := by
  rw [pairingTrace_eq_iff]
  change (ε I ≫ (I).map a.coevaluation' ≫ δ I X Y) ≫
    μ I X Y ≫ (I).map b.evaluation' ≫ η I = _
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc, ← Category.assoc ((I).map _),
    ← (I).map_comp, h, (I).map_smul, (I).map_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Functor.Monoidal.ε_η]

omit [Simple J] [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E] in
theorem cut_loop {X Y : A} (a : 𝟙_ A ⟶ X) (b : X ⟶ 𝟙_ A)
    (c : 𝟙_ A ⟶ Y) (e : Y ⟶ 𝟙_ A) :
    ((u.i ≫ a) ≫ b ≫ u.r) ⊗ₜ[ℂ] ((v.i ≫ c) ≫ e ≫ v.r) =
      (unitComponent ℂ u (End.of (a ≫ b)) * unitComponent ℂ v (End.of (c ≫ e))) •
        (𝟙 U ⊗ₜ[ℂ] 𝟙 V) := by
  rw [← TensorProduct.smul_tmul_smul,unitComponent_spec,unitComponent_spec]
  simp only [Category.assoc]

def odd : H := ⟨true,⟨J,Jᘁ⟩,d.first,d.second⟩

theorem simple_odd : Simple ((I).obj d.odd) := by
  let : Simple d.odd.val.left := inferInstanceAs (Simple J)
  let : Simple d.odd.val.right := simple_rightDual ℂ J
  exact (IsMultifusionCategory.semisimple (k := ℂ) _).simple_of_scalar_end ℂ
    ((bijective_algebraMap_end_map_iff ℂ I (Functor.FullyFaithful.ofFullyFaithful I) d.odd).mpr
      (Pair.scalars _))

attribute [local instance] simple_odd

theorem odd_degree :
    d.admissible.grading.degree (SimpleClass.of ((I).obj d.odd)) = -1 := by
  let i := SimpleClass.of ((I).obj d.odd)
  have e : (Pair.label (d.admissible.equiv.symm i)).deg = d.odd.deg := by
    exact FusionGrading.degree_eq_of_nonzero I Pair.deg (fun f h => Pair.off h f)
      (d.admissible.liftIso i) (SimpleClass.repOfIso ((I).obj d.odd)) (id_nonzero i.rep)
  exact congrArg Admissible.sign e

/-- The odd coefficient is self-dual. Its cup uses the two opposite
pairings of J and its cap has their order reversed. -/
@[instance_reducible] def selfPair (s : J ≅ (doubleDual A).obj J) :
    ExactPairing d.odd d.odd := by
  letI : ExactPairing (Jᘁ : A) J := reversePairing s
  exact Pair.oddPairing d.odd.ok d.odd.ok
    (LinearTensorProduct.pairDuality (⟨J,Jᘁ⟩ : L) ⟨Jᘁ,J⟩)

theorem odd_trace (s : J ≅ (doubleDual A).obj J) :
    (d.selfPair s).coevaluation' ≫ (d.selfPair s).evaluation' =
      blockNormOfIso ℂ u v s • 𝟙 (𝟙_ H) := by
  apply Pair.ext
  let a := HasRightDual.exact (X := J)
  let b := reversePairing s
  exact cut_loop (u := u) (v := v) a.coevaluation' b.evaluation' b.coevaluation' a.evaluation'

/-- Equation (9.4), with the left support restricted to E. -/
theorem odd_norm (s : J ≅ (doubleDual A).obj J)
    (t : (I).obj d.odd ≅ (doubleDual B).obj ((I).obj d.odd)) :
    squaredNormOfIso ℂ t = blockNormOfIso ℂ u v s ^ 2 := by
  let := d.selfPair s
  let a := mapExactPairing I d.odd d.odd
  have e : pairingTrace ℂ a a = blockNormOfIso ℂ u v s := d.map_trace _ _ (d.odd_trace s)
  rw [← pairingNorm_eq ℂ a a t,pairingNorm,e,pow_two]

@[instance_reducible] def even {x y z w : A} (hx : d.cut.allowed false ⟨x,y⟩)
    (hz : d.cut.allowed false ⟨z,w⟩) (a : ExactPairing x z) (b : ExactPairing y w) :
    ExactPairing (⟨false,_,hx⟩ : H) (⟨false,_,hz⟩ : H) :=
  Pair.evenPairing hx hz (LinearTensorProduct.pairDuality _ _)

theorem even_trace {x y z w : A} (hx : d.cut.allowed false ⟨x,y⟩)
    (hz : d.cut.allowed false ⟨z,w⟩) (a : ExactPairing x z) (b : ExactPairing y w)
    (c : ExactPairing z x) (e : ExactPairing w y) :
    (d.even hx hz a b).coevaluation' ≫ (d.even hz hx c e).evaluation' =
      (unitComponent ℂ u (End.of (a.coevaluation' ≫ c.evaluation')) *
        unitComponent ℂ v (End.of (b.coevaluation' ≫ e.evaluation'))) • 𝟙 (𝟙_ H) := by
  apply Pair.ext
  exact cut_loop (u := u) (v := v) a.coevaluation' c.evaluation' b.coevaluation' e.evaluation'

theorem even_norm {x y : A} (hx : d.cut.allowed false ⟨x,y⟩)
    (s : x ≅ (doubleDual A).obj x) (t : y ≅ (doubleDual A).obj y)
    {Z : B} [Simple Z] (e : Z ≅ (I).obj ⟨false,_,hx⟩) (m : Z ≅ (doubleDual B).obj Z) :
    squaredNormOfIso ℂ m = blockNormOfIso ℂ u u s * blockNormOfIso ℂ v v t := by
  let hz : d.cut.allowed false ⟨xᘁ,yᘁ⟩ := d.admissible.dual false _ hx
  let a := HasRightDual.exact (X := x)
  let b := HasRightDual.exact (X := y)
  let c := reversePairing s
  let f := reversePairing t
  let := d.even hx hz a b
  let := d.even hz hx c f
  let X : H := ⟨false,_,hx⟩
  let Y : H := ⟨false,_,hz⟩
  rw [← pairingNorm_eq_of_iso ℂ (mapExactPairing I X Y) (mapExactPairing I Y X) e m,
    pairingNorm, d.map_trace _ _ (d.even_trace hx hz a b c f),
    d.map_trace _ _ (d.even_trace hz hx c f a b)]
  unfold blockNormOfIso blockPairingNorm
  ac_rfl

end OrbitData
end CatLib.Frobenius.Exchange
