/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:13:11 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ExchangeLines
public import CatLib.TensorCategory.Module.InductionSymmetry
public import CatLib.FusionCategory.Pointed.MonoidalBoundary

/-! # The normalized center symmetry realizes the pointed stabilizer bijection -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits GradedVec TwistedGradedVec
  DualModuleCategory PointedPicard
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts braid finiteCharacters
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [CommGroup G] [Finite G] [IsAlgClosed k] [CharZero k]
  (a : cocycles G kˣ) (P : SubgroupDatum (assoc a))
local notation "T" => Vec a
local notation "Mod" => RightModules (Mon.X P.alg)
local notation "D" => DualModuleCategory T Mod k
local notation "J" => centerAction T Mod k ⋙ Center.forget D
local notation "L" => GradedVec.line k
local notation "I" => positiveInduction k T Mod
local notation "N" => FusionCenter.reverseBraided (A := T) ⋙ (J)
local instance inductionShiftColimits (X : T) : PreservesFiniteColimits (actionLeft Mod X) := (actionLeft_exact X).2

open SemisimpleModuleModel
open TwistedGradedVec.SubgroupDatum
set_option backward.isDefEq.respectTransparency false


theorem induction_character (b : BothInductions a P) (χ : G →* kˣ) :
    Nonempty ((N).obj (L (shift (parameter a P b).element χ)) ≅
      (J).obj (centralPair a (1,χ⁻¹)).obj) := by
  rw [Pair.formula]
  let t : P.H := (parameter a P b).β.symm (χ.domRestrict P.H)
  let y := t.val
  let ψ := χ / bilinear (form a) y
  have ker : Nonempty ((J).obj (centralPair a (y,ψ)).obj ≅ 𝟙_ D) := by
    apply (kernel_iff a P _ _).mpr
    refine ⟨t.property,MonoidHom.ext fun z => ?_⟩
    have s := modulePairing_polar a P t z
    have w : modulePairing a P z t = χ z := DFunLike.congr_fun
      ((parameter a P b).β.apply_symm_apply (χ.domRestrict P.H)) z
    change modulePairing a P t z = (χ z / bilinear (form a) y z)⁻¹
    rw [w] at s
    rw [inv_div]
    exact (eq_div_iff_mul_eq').mpr s
  let u := ((1 : G),χ⁻¹)
  let v := (y,ψ)
  have eq : u * v = negative (form a) y := by
    apply Prod.ext
    · exact one_mul _
    · change χ⁻¹ * (χ / bilinear (form a) y) = (bilinear (form a) y)⁻¹
      apply MonoidHom.ext
      intro x
      change (χ x)⁻¹ * (χ x / bilinear (form a) y x) = (bilinear (form a) y x)⁻¹
      rw [div_eq_mul_inv,inv_mul_cancel_left]
  let j := centralPair a u
  let l := centralPair a v
  have z : j*l = centralPair a (negative (form a) y) :=
    (map_mul (centralPairEquiv a) u v).symm.trans (congrArg (centralPairEquiv a) eq)
  let i : (centralPair a (negative (form a) y)).obj ≅ j.obj ⊗ l.obj :=
    eqToIso (congrArg CentralLine.obj z.symm) ≪≫ (j.tensorIso l).symm
  exact ⟨(J).mapIso ((negative_pair a y).some ≪≫ i) ≪≫
    (Functor.Monoidal.μIso (J) j.obj l.obj).symm ≪≫ (Iso.refl _ ⊗ᵢ ker.some) ≪≫ ρ_ _⟩


open FusionCenter BraidedAutEquivClass
attribute [local instance] centerRigid pointedDouble
local instance parameterLinear (Q : SubgroupDatum (assoc a)) :
    LinearModuleCategory (Vec a) (RightModules Q.alg.X) k :=
  RightModules.linearModuleCategory k Q.alg.X
local notation "K" => (reverseBraided (A := T) ⋙ centerAction T Mod k) ⋙ Center.forget (D)
local notation "Z" => Center (Vec a)
local instance inductionShiftAdditive (m : Mod) : (actionRight (T) m).Additive := Functor.additive_of_preserves_binary_products _

/-- The comparison in the center determines all shifts, including those
invisible to the boundary. -/
theorem induction_shift (b : BothInductions a P) (χ : G →* kˣ) :
    shift (stabilizerEquiv a (inductionStabilizer k (C := T) (M := Mod) b.2)) χ =
      shift (parameter a P b).element χ := by
  let : Functor.IsEquivalence (K) := b.2
  let H := (exists_stabilizer k (C := T) (M := Mod) b.2).choose
  obtain ⟨w,_⟩ := (exists_stabilizer k (C := T) (M := Mod) b.2).choose_spec.2
  let X := (centralPair a (1,χ)).obj
  let i := (doubleMarking a).autEquiv_iso H (1,χ)
  let f := (Center.forget (T)).mapIso i.some
  let g := (Center.forget (D)).mapIso (w.app X)
  let e := (K).mapIso f.symm ≪≫ g ≪≫ (J).mapIso (exchange_character a χ).some ≪≫
    (induction_character a P b χ).some.symm
  apply (degreeClasses (assoc a)).injective
  exact SimpleClass.of_eq_iff.mpr ⟨(K).preimageIso e⟩


/-- The actual symmetry associated to the module agrees with the
orthogonal stabilizer bijection on the entire Drinfeld center. -/
theorem inductionStabilizer_model (b : BothInductions a P) :
    inductionStabilizer k (C := T) (M := Mod) b.2 = picardStabilizer a
      ⟨Quotient.mk _ P.model,(invertibleClass_model a P).mpr b⟩ := by
  apply (stabilizerEquiv a).injective
  unfold picardStabilizer
  rw [Equiv.trans_apply,parameter_model a P b,Equiv.trans_apply]
  change _ = stabilizerEquiv a ((stabilizerEquiv a).symm _)
  rw [MulEquiv.apply_symm_apply]
  exact shift_injective (MonoidHom.ext (induction_shift a P b))

theorem inductionStabilizer_surjective (m : trivialOn k (Center.ofBraided (Vec a))) :
    ∃ (Q : SubgroupDatum (assoc a)) (b : BothInductions a Q),
      inductionStabilizer k (C := T) (M := RightModules Q.alg.X) b.2 = m := by
  obtain ⟨⟨x,Q,e,b⟩,rfl⟩ := (picardStabilizer a).surjective m
  subst x
  exact ⟨Q,b,inductionStabilizer_model a Q b⟩

end CatLib.AbelianThreeCocycle
