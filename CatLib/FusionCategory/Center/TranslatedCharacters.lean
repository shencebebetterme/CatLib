/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:40:50 +08:00
-/
module

public import CatLib.FusionCategory.Center.PerronOrbit
public import CatLib.FusionCategory.Center.NegativeSquare
public import CatLib.Modular.PairedOrbit

/-! # Negative translates of the character labels

The translate of a negative character label has twist minus one.
The four entries of the first matrix then agree up to the prescribed
signs. On the dimension orbit the sign of an arbitrary column is the
ratio of the two twists, fixed by every Galois automorphism. These are
the sign rules used in Palcoux, *Grothendieck rings of rank 5*, §5.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.NegativeCentralInvolution
open CategoryTheory MonoidalCategory CharacterProjector InducedUnit Restriction
  CongruenceProjection
open scoped Classical ComplexConjugate MatrixGroups
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {p : PivotalStructure C} (hs : p.IsSpherical) (Z : NegativeCentralInvolution p)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "T" => twistScalar ℂ (r)
local notation "S" => centerNormalizedS p (r)
local notation "unit" => (fusionUnitClass (C := Center C) ℂ)
local notation "J" => tensorSimplePerm (obj Z) (square Z)
local notation "ε" => Functor.mapIso (Center.forget C) (square Z)
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

open IntrinsicSphericalization
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "A" => characterLabel p hs
local notation "X" => pivotalLabels p hs
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
local notation "z" => GrothendieckRing.of (Functor.obj (Center.forget C) (obj Z))
local notation "d" => (∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i)^2)

private theorem label_support (χ : R) : A χ ∈ inducedUnitSupport (C:=C) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [vacuum_induction, (characterLabel_spec p hs χ).2.1]
    exact one_ne_zero⟩

theorem translated_twist (χ : R) : T (J (A χ)) = χ z := by
  have l : Line p (A χ) χ := SphericalCharacter.line p hs χ
  obtain ⟨v, nv, eval⟩ := (l.dimension_and_transfer hs).2
  exact twist_translate_of_negative_involution p hs Z.obj Z.square Z.dimension Z.twist
    (A χ) (label_support hs χ) nv (eval Z.obj.1)

omit [Fintype (SimpleClass (Center C))] in
theorem translated_column (χ : R) (b : L) : S (A χ) (J b) = χ z * S (A χ) b := by
  have l : Line p (A χ) χ := SphericalCharacter.line p hs χ
  change (r).sMatrix ℂ _ _ / _ = _ * (_ / _)
  rw [Z.sMatrix_sign_column hs (l.dimension_and_transfer hs).2, mul_div_assoc]
  rfl

theorem paired_character_entry (χ ψ : R)
    (neg : χ z = -1) (neg' : ψ z = -1) :
    pairedEntry J S (A χ) (A ψ) = 4 * S (A χ) (A ψ) := by
  have left : S (J (A χ)) (A ψ) = - S (A χ) (A ψ) := by
    have swap (a b : L) : S a b = S b a := congrArg (· / _) (sMatrix_swap (r) a b)
    rw [swap, Z.translated_column hs, neg', neg_one_mul, swap]
  have pair : S (J (A χ)) (J (A ψ)) = S (A χ) (A ψ) := by
    have h := twist_mul_sMatrix_orderTwo (r) Z.obj Z.square (A χ) (A ψ)
    dsimp only at h
    rw [Z.translated_twist hs, Z.translated_twist hs, neg, neg',
      (characterLabel_spec p hs χ).1, (characterLabel_spec p hs ψ).1] at h
    simp only [neg_mul_neg, one_mul] at h
    exact congrArg (· / _) h
  rw [pairedEntry, pair, left, Z.translated_column hs, neg]
  ring

theorem translated_pivotal (g : G) (b : L) :
    let a := T (J b) / T b
    (a = 1 ∨ a = -1) ∧ S (J (X g)) b = a * S (X g) b := by
  intro a
  let Y : ↥(inducedUnitSupport (C:=C)) :=
    ⟨X g, label_support hs (pivotalOrbit p hs g)⟩
  have l : Line p (X g) (pivotalOrbit p hs g) :=
    SphericalCharacter.line p hs (pivotalOrbit p hs g)
  obtain ⟨dim, tr⟩ := l.dimension_and_transfer hs
  obtain ⟨even, row⟩ := Z.galois_translated_vacuum_row hs (σ g).toRingEquiv
    (B:=Y) tr dim b
  have fixed : σ g a = a := by rcases even with h | h <;> simp [a, h]
  refine ⟨even, ?_⟩
  change S (J (X g)) b = σ g (a * pivotalDimension ℂ p b.rep.1 / d) at row
  rw [row, mul_div_assoc, map_mul, fixed, pivotalLabels_row]
  simp only [vacuum_entry, centerDimension_eq_pivotalDimension p (r) (centerBraidingTwist_induced p)]

variable {N : ℕ} [NeZero N]
    (M : CongruenceMatrices (N:=N)
      (fun i => (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) i)⁻¹)
      (centerNormalizedS p (ribbonCenterOfSpherical ℂ p hs)))
local notation "ζ" => ZMod.stdAddChar (1:ZMod N)
local notation "s" => inversion (ZMod N)
variable (π : (ZMod N)ˣ →* (dimensionField C ≃ₐ[ℚ] dimensionField C))
    (hπ : ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ),
      τ (ZMod.stdAddChar (1:ZMod N)) = ZMod.stdAddChar (1:ZMod N)^(u:ZMod N).val →
        ∀ x : dimensionField C, (π u x : ℂ) = τ x)

include hπ in
theorem translated_move (u : (ZMod N)ˣ) (g : G) :
    M.action (diagonal u⁻¹) (basisVector (J (X g))) = basisVector (J (X (π u * g))) := by
  obtain ⟨γ, power, diag⟩ := centerCyclotomicDiagonals p hs (r) (centerBraidingTwist_induced p) M
  apply (M.action s).injective
  ext b
  let a := T (J b) / T b
  have fix : γ u a = a := by
    rcases (Z.translated_pivotal hs g b).1 with h | h <;> simp [a, h]
  have orig := congrArg (fun v => M.action s v b) (pivotalLabels_move p hs M π hπ u g)
  change M.action s (M.action (diagonal u⁻¹) (basisVector (X g))) b =
    M.action s (basisVector (X (π u * g))) b at orig
  rw [diag, M.inversion_coord] at orig
  rw [diag, M.inversion_coord, (Z.translated_pivotal hs g b).2,
    (Z.translated_pivotal hs (π u * g) b).2, map_mul, orig]
  exact congrArg (· * _) fix

include hπ in
theorem pivotal_second_zero (surj : Function.Surjective π) (g : G) (b : L)
    (zero : M.second (basisVector unit) b = 0) :
    M.second (basisVector (X g)) b = 0 := by
  obtain ⟨u, rfl⟩ := surj g
  obtain ⟨γ, power, diag⟩ := centerCyclotomicDiagonals p hs (r) (centerBraidingTwist_induced p) M
  have h := M.galois_second_zero u (γ u) (stdAddChar_one_primitive N) (power u)
    (diag u) (X 1) b (pivotalLabels_twist p hs 1) (by rwa [pivotalLabels_one p hs M])
  rwa [pivotalLabels_move p hs M π hπ, mul_one] at h

omit [NeZero N] in
theorem translated_second (g h : G) :
    M.second (basisVector (J (X g))) (X h) = M.second (basisVector (X g)) (J (X h)) ∧
    M.second (basisVector (J (X g))) (J (X h)) = M.second (basisVector (X g)) (X h) := by
  have swap (i j : L) : S i j = S j i := congrArg (· / _) (sMatrix_swap (r) i j)
  simp only [M.second_coord]
  constructor <;> apply Finset.sum_congr rfl <;> intro b _ <;>
    rw [swap b (X h), swap b (J (X h)), (Z.translated_pivotal hs g b).2,
      (Z.translated_pivotal hs h b).2]
  · ring
  · rcases (Z.translated_pivotal hs g b).1 with e | e <;> rw [e] <;> ring

include hπ in
theorem paired_second_entry (surj : Function.Surjective π) (g h : G) :
    pairedEntry J (fun a b => M.second (basisVector a) b) (X g) (X h) =
      2 * ((g*h) (pivotalIndicator p hs) : ℂ) := by
  have first : M.second (basisVector (X h)) (J unit) = 0 :=
    pivotal_second_zero hs M π hπ surj h (J unit) (Z.second_negative hs M)
  have other : M.second (basisVector unit) (J (X h)) = 0 := by
    have eq := (Z.translated_second hs M 1 h).1
    rw [pivotalLabels_one p hs M] at eq
    rw [← eq, M.second_swap (fun i j => congrArg (· / _) (sMatrix_swap (r) i j))]
    exact first
  have cross := pivotal_second_zero hs M π hπ surj g _ other
  simp only [pairedEntry, (Z.translated_second hs M g h).1, (Z.translated_second hs M g h).2,
    cross, pivotalLabels_second p hs M π hπ surj]
  ring

end CatLib.FusionCenter.NegativeCentralInvolution
