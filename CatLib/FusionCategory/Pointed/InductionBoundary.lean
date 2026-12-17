/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:33:58 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.PicardClasses

/-! # The pointed boundary compares positive and negative induction -/

@[expose] public section
noncomputable section
namespace CatLib.PointedPicard.Pair
open AbelianThreeCocycle
variable {G k : Type*} [CommGroup G] [Field k] [Finite G] [IsAlgClosed k] [CharZero k]
  {q : quadraticForms G kˣ} (p : Pair q)

/-- Remark 5.7, testing every label of the ambient group. -/
theorem boundary_iff (x y : G) : (boundary q p.element).val x = y ↔
    ∃ h : x / y ∈ p.B, ∀ b : p.B, p.β ⟨x / y,h⟩ b = bilinear q x b := by
  rw [boundary_apply,p.formula,div_eq_iff_eq_mul',← div_eq_iff_eq_mul]
  constructor
  · intro h
    let v := p.β.symm ((bilinear q x).domRestrict p.B)
    have w : x / y ∈ p.B := h.symm ▸ v.property
    refine ⟨w,fun b => ?_⟩
    rw [show (⟨x/y,w⟩ : p.B) = v from Subtype.ext h]
    exact DFunLike.congr_fun (p.β.apply_symm_apply _) b
  · rintro ⟨h,s⟩
    have u : p.β ⟨x/y,h⟩ = (bilinear q x).domRestrict p.B := MonoidHom.ext s
    exact congrArg Subtype.val ((p.β.eq_symm_apply).mpr u)

end CatLib.PointedPicard.Pair

namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits GradedVec TwistedGradedVec
  DualModuleCategory PointedPicard
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts braid finiteCharacters
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [CommGroup G] [Finite G] [IsAlgClosed k] [CharZero k]
  (a : cocycles G kˣ) (P : SubgroupDatum (assoc a))
local notation "T" => Vec a
local notation "M" => RightModules (Mon.X P.alg)
local notation "D" => DualModuleCategory T M k
local notation "J" => centerAction T M k ⋙ Center.forget D
local notation "L" => GradedVec.line k
local notation "I" => positiveInduction k T M
local notation "N" => FusionCenter.reverseBraided (A := T) ⋙ (J)
local instance (X : T) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

theorem induction_on_lines (b : BothInductions a P) (x y : G)
    (e : (PointedPicard.boundary (form a) (parameter a P b).element).val x = y) :
    Nonempty ((I).obj (L x) ≅ (N).obj (L y)) := by
  obtain ⟨h,f⟩ := ((parameter a P b).boundary_iff x y).mp e
  let t : P.H := ⟨x/y,h⟩
  let χ := bilinear (form a) y
  have ker : Nonempty ((J).obj (centralPair a (x / y,χ)).obj ≅ 𝟙_ D) := by
    apply (kernel_iff a P _ _).mpr
    refine ⟨h,MonoidHom.ext fun z => ?_⟩
    have s := modulePairing_polar a P t z
    have w : modulePairing a P z t = bilinear (form a) x z := f z
    rw [w,show t.val = x / y from rfl,map_div,MonoidHom.div_apply] at s
    change modulePairing a P t z = (bilinear (form a) y z)⁻¹
    exact mul_right_cancel (s.trans (div_eq_inv_mul _ _))
  let u := negative (form a) y
  let v := (x / y,χ)
  have eq : u * v = (x,1) := Prod.ext (mul_div_cancel _ _) (inv_mul_cancel χ)
  let j := centralPair a u
  let l := centralPair a v
  have z : j*l = centralPair a (x,1) :=
    (map_mul (centralPairEquiv a) u v).symm.trans (congrArg (centralPairEquiv a) eq)
  let i : (centralPair a (x,1)).obj ≅ j.obj ⊗ l.obj :=
    eqToIso (congrArg CentralLine.obj z.symm) ≪≫ (j.tensorIso l).symm
  exact ⟨(J).mapIso ((positive_pair a x).some ≪≫ i) ≪≫
    (Functor.Monoidal.μIso (J) j.obj l.obj).symm ≪≫ (Iso.refl _ ⊗ᵢ ker.some) ≪≫
    ρ_ _ ≪≫ (J).mapIso (negative_pair a y).some.symm⟩

/-- The boundary is the unique change of labels making equation (23) hold
on the simple objects. -/
theorem induction_on_lines_iff (b : BothInductions a P) (x y : G) :
    Nonempty ((I).obj (L x) ≅ (N).obj (L y)) ↔
      (PointedPicard.boundary (form a) (parameter a P b).element).val x = y := by
  refine ⟨?_,induction_on_lines a P b x y⟩
  rintro ⟨e⟩
  let : (N).IsEquivalence := b.2
  let i := (induction_on_lines a P b x _ rfl).some
  apply (degreeClasses (assoc a)).injective
  exact SimpleClass.of_eq_iff.mpr ⟨(N).preimageIso (i.symm ≪≫ e)⟩

end CatLib.AbelianThreeCocycle
