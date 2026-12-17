/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:29:28 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ActionKernel
public import CatLib.GroupTheory.PicardPairs

/-! # Invertibility of a transitive module over a braided pointed category -/

@[expose] public section
noncomputable section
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

theorem kernel_iff (x : G) (χ : G →* kˣ) :
    Nonempty ((J).obj (centralPair a (x,χ)).obj ≅ 𝟙_ D) ↔
      ∃ h : x ∈ P.H, modulePairing a P ⟨x,h⟩ = (χ.domRestrict P.H)⁻¹ := by
  rw [P.centralAction_iff (centralPair a (x,χ))]
  change (x ∈ P.H ∧ ∀ y ∈ P.H, P.pairing x y = χ y * a.val.2 x y) ↔ _
  constructor
  · rintro ⟨hx,f⟩
    refine ⟨hx,MonoidHom.ext fun y => ?_⟩
    change modulePairing a P _ y = (χ y)⁻¹
    rw [modulePairing_apply,← P.pairing_mem hx y.property,f _ y.property,mul_comm,div_mul_cancel_left]
  · rintro ⟨hx,f⟩
    refine ⟨hx,fun y hy => ?_⟩
    have e := DFunLike.congr_fun f ⟨y,hy⟩
    change modulePairing a P ⟨x,hx⟩ ⟨y,hy⟩ = (χ y)⁻¹ at e
    rw [modulePairing_apply,← P.pairing_mem hx hy,div_eq_iff_eq_mul] at e
    exact (inv_mul_eq_iff_eq_mul.mp e.symm)

theorem positive_equivalence_iff :
    (I).IsEquivalence ↔ Function.Bijective (modulePairing a P) := by
  rw [P.induction_equivalence_iff, Nat.bijective_iff_injective_and_card,
    injective_iff_map_eq_one, and_iff_left
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity P.H k).symm]
  constructor
  · intro ker x e
    apply Subtype.ext
    apply ker x.val
    have i := (kernel_iff a P x.val 1).mpr ⟨x.property,by
      rw [e]
      exact MonoidHom.ext fun _ => (inv_one (G := kˣ)).symm⟩
    exact ⟨(J).mapIso (positive_pair a x.val).some ≪≫ i.some⟩
  · rintro f x ⟨e⟩
    obtain ⟨hx,s⟩ := (kernel_iff a P x 1).mp
      ⟨(J).mapIso (positive_pair a x).some.symm ≪≫ e⟩
    exact congrArg Subtype.val (f ⟨x,hx⟩ (by
      rw [s]
      exact MonoidHom.ext fun _ => inv_one (G := kˣ)))

theorem perfect_flip (b : P.H →* P.H →* kˣ) (f : Function.Bijective b) :
    Function.Bijective b.flip := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨(injective_iff_map_eq_one _).mpr ?_,
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity P.H k).symm⟩
  intro x h
  rw [← CommGroup.forall_apply_eq_apply_iff _ («M» := k)]
  intro χ
  rw [map_one]
  obtain ⟨y,rfl⟩ := f.surjective χ
  exact DFunLike.congr_fun h y

theorem negative_kernel_iff (x : G) :
    Nonempty ((N).obj (L x) ≅ 𝟙_ D) ↔
      ∃ h : x ∈ P.H, (modulePairing a P).flip ⟨x,h⟩ = 1 := by
  let χ := (bilinear (form a) x)⁻¹
  let e := (J).mapIso (negative_pair a x).some
  refine Iff.trans (b := Nonempty ((J).obj (centralPair a (x,χ)).obj ≅ 𝟙_ D))
    ⟨fun ⟨i⟩ => ⟨e.symm ≪≫ i⟩,fun ⟨i⟩ => ⟨e ≪≫ i⟩⟩ ?_
  rw [kernel_iff]
  apply exists_congr
  intro hx
  rw [MonoidHom.ext_iff, MonoidHom.ext_iff]
  apply forall_congr'
  intro y
  let u : P.H := ⟨x,hx⟩
  change modulePairing a P u y = ((bilinear (form a) u y)⁻¹)⁻¹ ↔ modulePairing a P y u = 1
  rw [inv_inv,← modulePairing_polar,eq_comm,mul_eq_left]

theorem negative_equivalence_iff :
    (N).IsEquivalence ↔ Function.Bijective (modulePairing a P) := by
  have rev : (N).IsEquivalence ↔
      ∀ x : G, Nonempty ((N).obj (L x) ≅ 𝟙_ D) → x = 1 := by
    let := reverseBraiding (Vec a)
    exact P.induction_equivalence_iff
  rw [rev]
  constructor
  · intro f
    apply perfect_flip a P (modulePairing a P).flip
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨(injective_iff_map_eq_one _).mpr ?_,
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity P.H k).symm⟩
    exact fun x e => Subtype.ext (f x.val ((negative_kernel_iff a P x.val).mpr ⟨x.property,e⟩))
  · intro b x e
    obtain ⟨hx,r⟩ := (negative_kernel_iff a P x).mp e
    exact congrArg Subtype.val ((injective_iff_map_eq_one _).mp
      (perfect_flip a P (modulePairing a P) b).injective ⟨x,hx⟩ r)

end CatLib.AbelianThreeCocycle
