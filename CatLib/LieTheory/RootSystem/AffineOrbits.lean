/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:27:41 +08:00
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Regular orbits modulo the level lattice

Use the coweight realization of the affine Weyl group. A weight is viewed
as a vector in the coweight space via the invariant form. At shifted
level `κ`, the open alcove is tested on `κ⁻¹ • x`. Lattice translations
then identify weights modulo `κ Q∨`. The orbit chart below includes each
wall point just once, even at an intersection of several walls.
-/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory.Affine

open RootPairing
open scoped Classical

variable {ι M V : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup V] [Module ℝ V]
  (P : RootPairing ι ℝ M V)

/-- The faithful linear action of the finite Weyl group on coweights. -/
abbrev Weyl := Subgroup.closure (Set.range P.coreflection)

theorem finite_weyl [Finite ι] [P.IsRootSystem] : Finite (Weyl P) := by
  have h : Weyl P = ((RootPairing.Equiv.weightHom P.flip).domRestrict
      P.flip.weylGroup).range := (P.flip.range_weylGroup_weightHom).symm
  rw [h]
  let := P.flip.finite_weylGroup
  exact Set.finite_range _

/-- The determinant character on the linear parts. -/
def sign : Weyl P →* ℂ :=
  Complex.ofRealHom.toMonoidHom.comp
    ((Units.coeHom ℝ).comp (LinearEquiv.det.comp (Weyl P).subtype))

/-- The determinant of `x ↦ x - α(x) • α∨` is `1 - α(α∨) = -1`. -/
theorem sign_reflection [FiniteDimensional ℝ V] (i : ι) :
    sign P ⟨P.coreflection i, Subgroup.subset_closure (Set.mem_range_self i)⟩ = -1 := by
  let b := Module.finBasis ℝ V
  let c := Module.Basis.singleton Unit ℝ
  let u := LinearMap.toSpanSingleton ℝ V (P.coroot i)
  have eq : (P.coreflection i).toLinearMap = LinearMap.id - u ∘ₗ P.root' i := rfl
  have hu : (P.root' i) ∘ₗ u = (2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
    ext
    simp [u, LinearMap.toSpanSingleton_apply, mul_comm]
  change ((↑(LinearEquiv.det (P.coreflection i)) : ℝ) : ℂ) = -1
  rw [LinearEquiv.coe_det, eq, ← LinearMap.det_toMatrix b, map_sub, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b c b, Matrix.det_one_sub_mul_comm,
    ← LinearMap.toMatrix_comp c b c, hu, map_smul, LinearMap.toMatrix_id, Matrix.det_unique]
  norm_num

theorem sign_sq [FiniteDimensional ℝ V] (w : Weyl P) : sign P w * sign P w = 1 := by
  suffices h : ∀ (g : V ≃ₗ[ℝ] V) (hg : g ∈ Weyl P), sign P ⟨g, hg⟩ * sign P ⟨g, hg⟩ = 1 from
    h w w.property
  intro g hg
  induction hg using Subgroup.closure_induction'' with
  | mem g hg | inv_mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    simp [sign_reflection]
  | one => exact (by rw [show (⟨1, _⟩ : Weyl P) = 1 from rfl, map_one, one_mul])
  | mul g h hg hh ih jh =>
    rw [show (⟨g * h, _⟩ : Weyl P) = (⟨g, hg⟩ : Weyl P) * ⟨h, hh⟩ from rfl, map_mul,
      mul_mul_mul_comm, ih, jh, one_mul]

variable [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  (b : P.Base) (L : Submodule ℤ V) (κ : ℝ)

/-- Points of the lattice strictly inside the alcove dilated by `κ`. -/
abbrev Interior := {x : L // κ⁻¹ • (x : V) ∈ fundamentalAlcove P b}

variable {A : Type*} [MulAction (Weyl P) A] (q : L → A)
  (period : ∀ x y, q x = q y ↔ κ⁻¹ • ((x : V) - y) ∈ P.corootSpan ℤ)
  (stable : ∀ w : Weyl P, ∀ x : L, w.val x ∈ L)
  (act : ∀ w : Weyl P, ∀ x : L, w • q x = q ⟨w.val x, stable w x⟩)

/-- The regular part of the orbit chart sends `(x,w)` to `[w x]`. -/
def orbit (u : Interior P b L κ × Weyl P) : A := u.2 • q u.1.val

include period act in
theorem orbit_injective (hκ : κ ≠ 0) : Function.Injective (orbit P b L κ q) := by
  rintro ⟨x,g⟩ ⟨y,h⟩ eq
  change g • q x.val = h • q y.val at eq
  let w := h⁻¹ * g
  have he : q y.val = w • q x.val := by
    unfold w
    rw [mul_smul, eq, inv_smul_smul]
  rw [act] at he
  let z := κ⁻¹ • ((y.val : V) - w.val x.val)
  have hz : z ∈ P.corootSpan ℤ := (period _ _).mp he
  let f := AffineEquiv.constVAdd ℝ V z * w.val.toAffineEquiv
  have mem : f ∈ P.affineWeylGroup :=
    mul_mem (P.constVAdd_mem_affineWeylGroup hz) (P.toAffineEquiv_mem_affineWeylGroup w.property)
  have fm : f (κ⁻¹ • (x.val : V)) = κ⁻¹ • (y.val : V) := by
    change z + w.val (κ⁻¹ • (x.val : V)) = _
    unfold z
    rw [map_smul, smul_sub, sub_add_cancel]
  have hf : f = 1 := eq_one_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove
    b mem x.property (fm.symm ▸ y.property)
  have hw : w = 1 := Subtype.ext (congrArg AffineEquiv.linear hf)
  have hgh : g = h := (inv_mul_eq_one.mp hw).symm
  rw [hf] at fm
  change κ⁻¹ • (x.val : V) = κ⁻¹ • (y.val : V) at fm
  have hxy : x = y := Subtype.ext (Subtype.ext (smul_right_injective V (inv_ne_zero hκ) fm))
  exact Prod.ext hxy hgh

variable (translations : ∀ v ∈ P.corootSpan ℤ, κ • v ∈ L)
  (surj : Function.Surjective q)

include period act translations in
/-- A point off the affine walls lies in the orbit of an interior weight. -/
theorem mem_range_orbit (hκ : κ ≠ 0) (x : L)
    (hx : ∀ j (n : ℤ), P.root' j (κ⁻¹ • (x : V)) ≠ n) :
    q x ∈ Set.range (orbit P b L κ q) := by
  obtain ⟨f,hf,hfx⟩ := exists_mem_affineWeylGroup_apply_mem_fundamentalAlcove b hx
  obtain ⟨hw,hv⟩ := P.mem_affineWeylGroup_iff.mp hf
  let w : Weyl P := ⟨f.linear, hw⟩
  let y : L := ⟨w.val x + κ • f 0, L.add_mem (stable w x) (translations _ hv)⟩
  have hy : κ⁻¹ • (y : V) ∈ fundamentalAlcove P b := by
    rw [AffineEquiv.apply_eq_linear_add f, map_smul] at hfx
    change κ⁻¹ • (f.linear x + κ • f 0) ∈ _
    rwa [smul_add, inv_smul_smul₀ hκ]
  refine ⟨(⟨y,hy⟩,w⁻¹), ?_⟩
  change w⁻¹ • q y = q x
  rw [inv_smul_eq_iff, act, period]
  change κ⁻¹ • (w.val x + κ • f 0 - w.val x) ∈ _
  rwa [add_sub_cancel_left, inv_smul_smul₀ hκ]

/-- The part of the level quotient outside the free orbits. -/
abbrev Singular := {a : A // a ∉ Set.range (orbit P b L κ q)}

include period act translations surj in
/-- Every singular class is fixed by a finite reflection of determinant `-1`. -/
theorem stabilizer [FiniteDimensional ℝ V] (hκ : κ ≠ 0) (a : Singular P b L κ q) :
    ∃ w : Weyl P, w • a.val = a.val ∧ sign P w = -1 := by
  obtain ⟨x,hx⟩ := surj a.val
  have hs : ¬∀ j (n : ℤ), P.root' j (κ⁻¹ • (x : V)) ≠ n := fun h =>
    a.property (hx ▸ mem_range_orbit P b L κ q period stable act translations hκ x h)
  push Not at hs
  obtain ⟨i,n,hn⟩ := hs
  let w : Weyl P := ⟨P.coreflection i, Subgroup.subset_closure (Set.mem_range_self i)⟩
  refine ⟨w, ?_, sign_reflection P i⟩
  rw [← hx, act, period]
  change κ⁻¹ • (P.coreflection i x - (x : V)) ∈ _
  have en := P.affineCoreflection_apply_of_root'_eq hn
  rw [P.affineCoreflection_apply] at en
  rw [smul_sub, ← map_smul]
  have e := eq_sub_of_add_eq en
  rw [e, sub_right_comm, sub_self, zero_sub, Int.cast_smul_eq_zsmul]
  exact (P.corootSpan ℤ).neg_mem ((P.corootSpan ℤ).smul_mem n
    (Submodule.subset_span (Set.mem_range_self i)))

include period act in
/-- The chart used in alternating Fourier orthogonality. The regular branch
has one copy of the Weyl group per alcove point. -/
def chart (hκ : κ ≠ 0) : (Interior P b L κ × Weyl P) ⊕ Singular P b L κ q ≃ A :=
  (Equiv.sumCongr (Equiv.ofInjective _ (orbit_injective P b L κ q period stable act hκ))
    (Equiv.refl _)).trans (Equiv.sumCompl _)

end CatLib.LieTheory.Affine
