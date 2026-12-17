/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:26:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidSpectrum
public import CatLib.FusionCategory.Frobenius.Meridian
public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings

/-!
# Padding a multiplicity representation with stationary strands

For the passage to sphere blocks in §4 of Hexagon 2612.01644v2, a
coevaluation turns the incoming object into an extra strand. Additional
stationary strands can carry the unit. All colors are realized in one
fixed direct sum. This reduces the spectral question to arbitrarily
large tensor powers with source the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidedCategory Limits ArtinBraid FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace BraidPadding

/-- Crossings are indexed from the right, so appending the stationary
strand on the right increases the depth of each generator by one. -/
def shift (n : ℕ) (i : Fin (n - 1)) : Fin (n + 1 - 1) := ⟨i.val + 1, by omega⟩

def addStrand (n : ℕ) : GroupOn n →* GroupOn (n + 1) :=
  ArtinBraid.lift (fun i ↦ generator (n + 1) (shift n i))
    (fun i j hij ↦ by
      have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation (n + 1) r})
        (x := FreeGroup.of (shift n i) * FreeGroup.of (shift n j))
        (y := FreeGroup.of (shift n j) * FreeGroup.of (shift n i))
        (Relation.distant _ _ (by simp only [shift]; omega))
      simpa only [generator, PresentedGroup.of, map_mul] using e)
    (fun i j hij ↦ by
      have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation (n + 1) r})
        (x := FreeGroup.of (shift n i) * FreeGroup.of (shift n j) * FreeGroup.of (shift n i))
        (y := FreeGroup.of (shift n j) * FreeGroup.of (shift n i) * FreeGroup.of (shift n j))
        (Relation.adjacent _ _ (by simp only [shift]; omega))
      simpa only [generator, PresentedGroup.of, map_mul] using e)

@[simp] theorem addStrand_generator (n : ℕ) (i : Fin (n - 1)) :
    addStrand n (generator n i) = generator (n + 1) (shift n i) :=
  lift_generator ..

/-- Add one dual strand, then `m` unit strands. -/
def pad (n : ℕ) : (m : ℕ) → GroupOn n →* GroupOn (n + 1 + m)
  | 0 => addStrand n
  | m + 1 => (addStrand _).comp (pad n m)

section Braided
variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}

abbrev word (X : C) (n : ℕ) := InvolutiveCrossing.power (tensorRight X) (𝟙_ C) n

def powerMap (f : X ⟶ Y) : (n : ℕ) → word X n ⟶ word Y n
  | 0 => 𝟙 _
  | n + 1 => powerMap f n ⊗ₘ f

theorem powerMap_retract (e : Retract X Y) (n : ℕ) :
    powerMap e.i n ≫ powerMap e.r n = 𝟙 _ := by
  induction n with
  | zero => simp [powerMap]
  | succ n ih =>
    rw [powerMap, powerMap, tensorHom_comp_tensorHom, ih, e.retract, id_tensorHom_id]
    rfl

variable [BraidedCategory C]

abbrev move (X : C) {n : ℕ} (b : GroupOn n) := (action X (𝟙_ C) n b).asIso.hom

theorem move_addStrand (X : C) {n : ℕ} (b : GroupOn n) :
    move X (addStrand n b) = move X b ▷ X := by
  have eq : (action X (𝟙_ C) (n + 1)).comp (addStrand n) =
      ((tensorRight X).mapAut (word X n)).comp (action X (𝟙_ C) n) := by
    apply PresentedGroup.ext
    intro i
    change action X (𝟙_ C) (n + 1) (addStrand n (generator n i)) =
      (tensorRight X).mapAut (word X n) (action X (𝟙_ C) n (generator n i))
    rw [addStrand_generator, action_generator, action_generator]
    rfl
  exact congrArg (fun u ↦ u.asIso.hom) (DFunLike.congr_fun eq b)

theorem crossing_powerMap (f : X ⟶ Y) (n i : ℕ) (hi : i + 1 < n) :
    (crossing X (𝟙_ C) n i).hom ≫ powerMap f n =
      powerMap f n ≫ (crossing Y (𝟙_ C) n i).hom := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        rw [crossing, crossing, powerMap, powerMap]
        simp only [lastCrossing, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
        rw [associator_naturality_assoc, Category.assoc, Category.assoc,
          ← associator_inv_naturality, whiskerLeft_comp_tensorHom_assoc,
          tensorHom_comp_whiskerLeft_assoc, braiding_naturality]
    | succ i =>
      rw [crossing, crossing, powerMap]
      change _ ▷ _ ≫ _ = _ ≫ _ ▷ _
      rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, ih i (by omega)]

/-- Naturality holds for all braids, including negative crossings. -/
theorem move_powerMap (f : X ⟶ Y) {n : ℕ} (b : GroupOn n) :
    move X b ≫ powerMap f n = powerMap f n ≫ move Y b := by
  have hb : b ∈ Subgroup.closure (Set.range (generator n)) := by
    rw [generator, PresentedGroup.closure_range_of]
    trivial
  induction hb using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    unfold move
    rw [action_generator, action_generator]
    exact crossing_powerMap f n i (by omega)
  | one => simp [move]
  | mul a b _ _ ha hb =>
    unfold move at *
    rw [map_mul, map_mul, Aut.mul_asIso, Aut.mul_asIso, Iso.trans_hom, Iso.trans_hom,
      Category.assoc, ha, ← Category.assoc, hb, Category.assoc]
  | inv a _ ha =>
    unfold move at *
    apply (cancel_epi (action X (𝟙_ C) n a).asIso.hom).mp
    rw [map_inv, map_inv, Aut.inv_asIso, Aut.inv_asIso, Iso.symm_hom, Iso.symm_hom,
      Iso.hom_inv_id_assoc, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

end Braided

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {X S Y : C}
    (e : Retract X Y) (d : Retract (Sᘁ : C) Y)

/-- Bend the input strand by coevaluation and include every factor into
the larger object. -/
def step (n : ℕ) : (S ⟶ word X n) →ₗ[k] (𝟙_ C ⟶ word Y (n + 1)) :=
  (Linear.rightComp k (𝟙_ C) (powerMap e.i n ⊗ₘ d.i)).comp
    (bendEquiv k S (word X n)).toLinearMap

omit [BraidedCategory C] in
theorem step_injective (n : ℕ) : Function.Injective (step k e d n) := by
  intro f g h
  apply (bendEquiv k S (word X n)).injective
  change _ ≫ (powerMap e.i n ⊗ₘ d.i) = _ ≫ (powerMap e.i n ⊗ₘ d.i) at h
  have t := congrArg (· ≫ (powerMap e.r n ⊗ₘ d.r)) h
  simp only [Category.assoc, tensorHom_comp_tensorHom, powerMap_retract,
    Retract.retract, id_tensorHom_id, Category.comp_id] at t
  exact t

theorem step_intertwine {n : ℕ} (b : GroupOn n) (f : S ⟶ word X n) :
    step k e d n (braidMultiplicityAction k X S n b f) =
      braidMultiplicityAction k Y (𝟙_ C) (n + 1) (addStrand n b) (step k e d n f) := by
  change bendEquiv k S _ (f ≫ move X b) ≫ (powerMap e.i n ⊗ₘ d.i) =
    (bendEquiv k S _ f ≫ (powerMap e.i n ⊗ₘ d.i)) ≫ move Y (addStrand n b)
  rw [bendEquiv_apply, bendEquiv_apply, move_addStrand, bent, bent, comp_whiskerRight]
  simp only [Category.assoc, whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight,
    move_powerMap]

include e d in
/-- The same inclusion works for the whole braid group. After the first
step, repeat the construction on the unit source using its trivial dual. -/
theorem exists_embedding_of_retracts (u : Retract (𝟙_ C) Y) (n m : ℕ) :
    ∃ i : (S ⟶ word X n) →ₗ[k] (𝟙_ C ⟶ word Y (n + 1 + m)),
      Function.Injective i ∧ ∀ b f, i (braidMultiplicityAction k X S n b f) =
        braidMultiplicityAction k Y (𝟙_ C) (n + 1 + m) (pad n m b) (i f) := by
  induction m with
  | zero => exact ⟨step k e d n, step_injective k e d n, step_intertwine k e d⟩
  | succ m ih =>
    obtain ⟨i, hi, eq⟩ := ih
    let e' := Retract.refl Y
    let d' := (Retract.ofIso unitRightDual).trans u
    refine ⟨(step k e' d' (n + 1 + m)).comp i,
      (step_injective k e' d' _).comp hi, fun b f ↦ ?_⟩
    exact (congrArg (step k e' d' _) (eq b f)).trans
      (step_intertwine k e' d' (pad n m b) (i f))

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A single ambient color, independent of both lengths, suffices for
every multiplicity space with the given input and repeated object. -/
theorem exists_embedding (X S : C) :
    ∃ Y : C, ∀ n m : ℕ,
      ∃ i : (S ⟶ word X n) →ₗ[k] (𝟙_ C ⟶ word Y (n + 1 + m)),
        Function.Injective i ∧ ∀ b f, i (braidMultiplicityAction k X S n b f) =
          braidMultiplicityAction k Y (𝟙_ C) (n + 1 + m) (pad n m b) (i f) := by
  let Z := (Sᘁ : C) ⊞ (𝟙_ C)
  let e : Retract X (X ⊞ Z) := ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  let a : Retract Z (X ⊞ Z) := ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩
  let d : Retract (Sᘁ : C) Z := ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  let u : Retract (𝟙_ C) Z := ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩
  exact ⟨X ⊞ Z, exists_embedding_of_retracts k e (d.trans a) (u.trans a)⟩

end BraidPadding

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C]

variable (C) in
/-- Integral spectra on unit-source blocks in arbitrarily high degrees.
The good degrees may depend on the repeated object. -/
def HighUnitBraidSpectrum : Prop :=
  ∀ Y : C, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ (b : GroupOn n) (x : k),
    (braidMultiplicityAction k Y (𝟙_ C) n b).HasEigenvalue x → IsIntegral ℤ x

/-- Spectral integrality needs to be tested only on arbitrarily high
unit-source blocks. No semisimplicity of the group action is used. -/
theorem highUnitBraidSpectrum_iff :
    HighUnitBraidSpectrum k C ↔ MonochromaticBraidSpectrum k C := by
  constructor
  · intro h X S _ n b x hx
    obtain ⟨Y, embed⟩ := BraidPadding.exists_embedding k X S
    obtain ⟨l, hl, integral⟩ := h Y (n + 1)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
    obtain ⟨i, hi, eq⟩ := embed n m
    obtain ⟨f, hf, hn⟩ := hx.exists_hasEigenvector
    apply integral (BraidPadding.pad n m b)
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := i f)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun z ↦ hn (hi (z.trans (map_zero i).symm))⟩
    rw [← eq, Module.End.mem_eigenspace_iff.mp hf, map_smul]
  · intro h Y N
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    exact ⟨N, le_rfl, h Y (𝟙_ C) N⟩

variable (C) in
/-- Ordinary traces on the cofinal family of unit-source braid blocks. -/
def HighUnitBraidCharacters : Prop :=
  ∀ Y : C, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ b : GroupOn n,
    IsIntegral ℤ (LinearMap.trace k _ (braidMultiplicityAction k Y (𝟙_ C) n b))

/-- The reduction also works with ordinary characters instead of spectra,
since each selected degree includes all positive powers of each braid. -/
theorem highUnitBraidCharacters_iff [IsAlgClosed k] [CharZero k] :
    HighUnitBraidCharacters k C ↔ MonochromaticBraidSpectrum k C := by
  rw [← highUnitBraidSpectrum_iff]
  constructor
  · intro h Y N
    obtain ⟨n, hn, traces⟩ := h Y N
    exact ⟨n, hn, fun b _ hx ↦ braid_eigenvalue_isIntegral_of_power_traces
      k Y (𝟙_ C) b (fun m _ ↦ traces (b ^ m)) hx⟩
  · intro h Y N
    obtain ⟨n, hn, spectrum⟩ := h Y N
    refine ⟨n, hn, fun b ↦ ?_⟩
    simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues _ (spectrum b) 1

end CatLib.Frobenius
