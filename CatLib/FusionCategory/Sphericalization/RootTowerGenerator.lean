/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:26:44 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RootTowerGrading
public import CatLib.TensorCategory.Classification
public import CatLib.TensorCategory.Semisimple.TensorSupport

/-! # The compatible roots of the sign and their tensor powers

The unit with phase `exp(2πi/(2N))` is the distinguished root. Every simple
of the higher cover is a power of this root tensored with a simple from
the lower cover. We use the same root for all inclusions ending at this stage.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootCover

open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open QuarterCover (phase phase_lift)
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable {N M : ℕ} [NeZero N] [NeZero M]
variable {k : ℕ} [NeZero k]

local notation "μ" => rootsOfUnity (2 * N) ℂ
local notation "U" => 𝟙_ C

/-- Canonical primitive root of order `2N`. -/
def xi (N : ℕ) [NeZero N] : rootsOfUnity (2 * N) ℂ :=
  rootsOfUnity.mkOfPowEq _ (Complex.isPrimitiveRoot_exp (2*N) NeZero.out).pow_eq_one

theorem xi_primitive : IsPrimitiveRoot (xi N).val.val (2*N) :=
  Complex.isPrimitiveRoot_exp (2*N) NeZero.out

theorem xi_sign : (xi N).val.val ^ N = -1 := by
  have h : ((xi N).val.val ^ N) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm N 2]
    exact xi_primitive.pow_eq_one
  rcases sq_eq_one_iff.mp h with he|he
  · have le := Nat.le_of_dvd (NeZero.pos N) (xi_primitive.dvd_of_pow_eq_one N he)
    have := NeZero.pos N
    omega
  · exact he

theorem xi_compatible (hk : M = N * k) :
    (xi M).val.val ^ k = (xi N).val.val := by
  change Complex.exp _ ^ k = Complex.exp _
  rw [← Complex.exp_nat_mul]
  congr 1
  rw [hk, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr NeZero.out
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr NeZero.out
  field_simp

/-- The distinguished `N`-th root of the sign. -/
def root (N : ℕ) [NeZero N] : Cover C N := uniform (xi N) U

/-- Tensoring on the left by a lifted unit multiplies the phase. -/
def unitTensorUniform (z w : μ) (X : C) :
    uniform z U ⊗ uniform w X ≅ uniform (z * w) X :=
  isoMk (λ_ X) (by
    change (λ_ X).hom ≫ (uniform (z * w) X).lift.hom =
      (((uniform z U).lift.hom ⊗ₘ (uniform w X).lift.hom) ≫ _) ≫ _
    rw [unit_lift, uniform_component, uniform_component]
    exact scale_left ((BalancedCover.comparison (C := C)).app X) z.val.val w.val.val)

def uniformUnitIso : uniform (1 : μ) U ≅ 𝟙_ (Cover C N) :=
  isoMk (Iso.refl _) (by
    change 𝟙 U ≫ doubleDualUnit.hom = (uniform (1 : μ) U).lift.hom ≫ (doubleDual C).map (𝟙 U)
    erw [unit_lift, Category.id_comp, (doubleDual C).map_id U, Category.comp_id]
    exact (one_smul ℂ _).symm)

/-- Tensor powers of the chosen root are lifts of the corresponding scalar powers. -/
def rootPowerIso (N : ℕ) [NeZero N] : (n : ℕ) →
    tensorPowerObject (root C N) n ≅ uniform (xi N ^ n) U
  | 0 => by rw [pow_zero]; exact (uniformUnitIso C).symm
  | n + 1 => by
    rw [pow_succ']
    exact whiskerLeftIso (root C N) (rootPowerIso N n) ≪≫ unitTensor (xi N) (xi N ^ n)

/-- The middle power is the negative lift. -/
def rootPowerSign (N : ℕ) [NeZero N] :
    tensorPowerObject (root C N) N ≅ normalized N (signObject C) :=
  rootPowerIso C N N ≪≫ isoMk (Iso.refl _) (by
    change 𝟙 U ≫ (signObject C).lift.1.hom =
      (uniform (xi N ^ N) U).lift.hom ≫ (doubleDual C).map (𝟙 U)
    erw [unit_lift, Category.id_comp, (doubleDual C).map_id U, Category.comp_id]
    change (-1 : ℂ) • (BalancedCover.lift C U).1.hom = ((xi N).val ^ N).val • doubleDualUnit.hom
    rw [Units.val_pow_eq_pow_val, xi_sign, BalancedCover.lift_unit])

/-- The `2N`-th tensor power is the unit. -/
def rootPowerUnit (N : ℕ) [NeZero N] :
    tensorPowerObject (root C N) (2*N) ≅ 𝟙_ (Cover C N) :=
  rootPowerIso C N (2*N) ≪≫ by
    rw [show xi N ^ (2*N) = 1 from Subtype.ext ((mem_rootsOfUnity ..).mp (xi N).property)]
    exact uniformUnitIso C

/-- The root at one stage is a power of the root at every higher stage. -/
def rootPowerInclusion (hk : M = N * k) :
    tensorPowerObject (root C M) k ≅ (inclusion C (show N ∣ M from ⟨k,hk⟩)).obj (root C N) :=
  rootPowerIso C M k ≪≫ isoMk (Iso.refl _) (by
    change 𝟙 U ≫ (uniform (xi N) U).lift.hom =
      (uniform (xi M ^ k) U).lift.hom ≫ (doubleDual C).map (𝟙 U)
    erw [unit_lift, unit_lift, Category.id_comp, (doubleDual C).map_id U, Category.comp_id]
    change (xi N).val.val • doubleDualUnit.hom = ((xi M).val ^ k).val • doubleDualUnit.hom
    rw [Units.val_pow_eq_pow_val, xi_compatible hk])

/-- Every scalar phase is a power of the chosen root. -/
theorem exists_xi_pow (z : μ) : ∃ n < 2 * N, xi N ^ n = z := by
  obtain ⟨n,hn,e⟩ := xi_primitive.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' ..).mp z.property)
  refine ⟨n,hn,Subtype.ext (Units.ext ?_)⟩
  change ((xi N).val ^ n).val = z.val.val
  rw [Units.val_pow_eq_pow_val, e]

variable {C}

/-- A simple at the upper stage is a translate of a lower simple by a power
of the root. Only exponents strictly less than the index are needed. -/
theorem simple_decomposition (hk : M = N * k) (A : Cover C M) [Simple A] :
    ∃ n < k, ∃ B : Cover C N, Simple B ∧
      Nonempty (A ≅ tensorPowerObject (root C M) n ⊗
        (inclusion C (show N ∣ M from ⟨k,hk⟩)).obj B) := by
  obtain ⟨z,⟨e⟩⟩ := exists_uniform_iso A
  obtain ⟨m,_,rfl⟩ := exists_xi_pow z
  let w := xi M ^ (k * (m / k))
  have hw : w.val.val ^ (2*N) = 1 := by
    change ((xi M).val ^ (k * (m / k))).val ^ (2*N) = 1
    rw [Units.val_pow_eq_pow_val, ← pow_mul,
      show k * (m / k) * (2*N) = 2*M * (m / k) by rw [hk]; ring, pow_mul,
      xi_primitive.pow_eq_one, one_pow]
  let B : Cover C N :=
    ⟨A.obj, (uniform w A.obj).lift, by
      rw [uniform_phase]
      change (w.val.val • (1 : End A.obj)) ^ (2*N) = 1
      rw [smul_pow, hw, one_smul, one_pow]⟩
  let : Simple B.obj := simple_underlying A
  refine ⟨m % k, Nat.mod_lt _ (NeZero.pos k), B, simple_of_underlying _, ⟨e ≪≫ ?_⟩⟩
  have p : xi M ^ m = xi M ^ (m % k) * w := by
    unfold w
    rw [← pow_add, Nat.mod_add_div]
  rw [p]
  exact (unitTensorUniform C _ _ _).symm ≪≫
    whiskerRightIso (rootPowerIso C M _).symm (uniform w A.obj)

/-- The normalized image is precisely the lower stage at index one. -/
theorem normalized_image :
    (normalizedFunctor C N).essImage = (inclusion C (one_dvd N)).essImage := by
  rw [← normalized_inclusion C (one_dvd N), Functor.essImage_comp_of_essSurj]

/-- The simple-object version of the direct sum over the translates of the
sphericalization. -/
theorem simple_normalized_decomposition (A : Cover C N) [Simple A] :
    ∃ n < N, ∃ B : BalancedCover.Cover C, Simple B ∧
      Nonempty (A ≅ tensorPowerObject (root C N) n ⊗ normalized N B) := by
  obtain ⟨n,hn,B,hB,⟨e⟩⟩ := simple_decomposition (one_mul N).symm A
  obtain ⟨Y,⟨d⟩⟩ := Functor.EssSurj.mem_essImage (normalizedFunctor C 1) B
  let : Simple ((normalizedFunctor C 1).obj Y) := Simple.of_iso d
  exact ⟨n,hn,Y,(normalizedFunctor C 1).simple_of_simple_obj _,
    ⟨e ≪≫ whiskerLeftIso _ ((inclusion C (one_dvd N)).mapIso d.symm)⟩⟩

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The sphericalization and the root generate the whole tensor category. -/
theorem generated {P : ObjectProperty (Cover C N)} (hP : IsTensorSubcategory P)
    (ht : P (root C N)) (hs : ∀ B, P (normalized N B)) (X : Cover C N) : P X := by
  have pow (n : ℕ) : P (tensorPowerObject (root C N) n) := by
    induction n with
    | zero => exact hP.unit
    | succ n ih => exact hP.tensor ht ih
  apply (hP.iff_support_of_semisimple (IsMultifusionCategory.semisimple ℂ X)).mpr
  intro i _
  obtain ⟨n,_,B,_,⟨e⟩⟩ := simple_normalized_decomposition i.rep
  exact hP.of_iso e.symm (hP.tensor (pow n) (hs B))

end CatLib.RootCover
