/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:08:14 +08:00
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-! # Integral forms from characters

An algebraic route to the lattice assertion in Corollary 4.4 of Hexagon
2612.01644v2, given a semisimple representation over a number field and
integral character values. No finiteness of the monoid is needed.

The image algebra is semisimple, so an idempotent detects each nonzero
principal left ideal by ordinary trace. Finitely many translates of the
character therefore embed the integral span of the operators in a finite
free module. Applying these operators to a basis gives a full invariant
lattice. It is projective, and extension of scalars recovers the action.
-/

public section
namespace CatLib.Frobenius
open NumberField Module
open scoped MonoidAlgebra nonZeroDivisors

variable {K G V : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (ρ : Representation K G V)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on a basis embeds the image algebra, as a left module,
into a finite sum of copies of the representation. -/
theorem isSemisimpleRing_image [ρ.IsSemisimpleRepresentation] :
    IsSemisimpleRing ρ.asAlgebraHom.range := by
  let A := ρ.asAlgebraHom.range
  let f : K[G] →+* A := ρ.asAlgebraHom.rangeRestrict.toRingHom
  let : Module K[G] A := Module.compHom A f
  have : RingHomSurjective f := ⟨ρ.asAlgebraHom.rangeRestrict_surjective⟩
  let e : A →ₛₗ[f] A := { AddMonoidHom.id A with map_smul' := fun _ _ => rfl }
  change IsSemisimpleRing A
  rw [IsSemisimpleRing, ← e.isSemisimpleModule_iff_of_bijective Function.bijective_id]
  have : IsSemisimpleModule K[G] ρ.asModule :=
    ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp inferInstance
  let b := Module.finBasis K V
  let T : A →ₗ[K[G]] (Fin (finrank K V) → ρ.asModule) := {
    toFun x i := ρ.asModuleEquiv.symm (x.val (b i))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply IsSemisimpleModule.of_injective T
  intro x y h
  exact Subtype.ext (b.ext fun i => ρ.asModuleEquiv.symm.injective (congrFun h i))

omit [FiniteDimensional K V] in
/-- The image algebra is the linear span of the representing operators. -/
theorem image_eq_span_range :
    ρ.asAlgebraHom.range.toSubmodule = Submodule.span K (Set.range ρ) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change ρ.asAlgebraHom x ∈ Submodule.span K (Set.range ρ)
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [ρ.asAlgebraHom_of]
      exact Submodule.subset_span (Set.mem_range_self g)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact ⟨_, ρ.asAlgebraHom_of g⟩

/-- In characteristic zero a nonzero idempotent has nonzero trace. Applying
this to a generator of the left ideal of `x` proves nondegeneracy. -/
theorem trace_separates_image [CharZero K] [ρ.IsSemisimpleRepresentation]
    {x : Module.End K V} (hx : x ∈ Submodule.span K (Set.range ρ))
    (h : ∀ y ∈ Submodule.span K (Set.range ρ), LinearMap.trace K V (y * x) = 0) :
    x = 0 := by
  rw [← image_eq_span_range ρ] at hx h
  let A := ρ.asAlgebraHom.range
  have : IsSemisimpleRing A := isSemisimpleRing_image ρ
  let z : A := ⟨x, hx⟩
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {z})
  have hmem : e ∈ Ideal.span {z} := hI.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  have he₀ : e.val = 0 := by
    apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero
      (show IsIdempotentElem e.val from congrArg Subtype.val he)
    rw [← ha]
    exact h a.val a.property
  have hmem' : z ∈ Ideal.span {e} := hI ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem'
  change z.val = 0
  rw [← hb, Subalgebra.coe_mul, he₀, mul_zero]

variable [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- Integral characters force finite generation of the operator span over
the ring of integers, by the nondegenerate trace pairing. -/
theorem fg_operator_span [ρ.IsSemisimpleRepresentation]
    (h : ∀ g, IsIntegral ℤ (LinearMap.trace K V (ρ g))) :
    (Submodule.span (𝓞 K) (Set.range ρ)).FG := by
  classical
  let N := Submodule.span (𝓞 K) (Set.range ρ)
  obtain ⟨s, hs, hsp⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := K) (Set.range ρ)).mp
      (IsNoetherian.noetherian _)
  have hint (y : s) (x : Module.End K V) (hx : x ∈ N) :
      IsIntegral ℤ (LinearMap.trace K V (y.val * x)) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg⟩ := hs y.property
      obtain ⟨u, rfl⟩ := hx
      rw [← hg, ← map_mul]
      exact h _
    | zero => rw [mul_zero, map_zero]; exact isIntegral_zero
    | add a b _ _ ha hb => rw [mul_add, map_add]; exact ha.add hb
    | smul r a _ ha =>
      rw [← IsScalarTower.algebraMap_smul K, Algebra.mul_smul_comm, map_smul, smul_eq_mul]
      exact r.property.mul ha
  let T : N →ₗ[𝓞 K] (s → 𝓞 K) := {
    toFun x y := ⟨LinearMap.trace K V (y.val * x.val), hint y _ x.property⟩
    map_add' x z := by
      ext y
      change LinearMap.trace K V (y.val * (x.val + z.val)) = _ + _
      rw [mul_add, map_add]
    map_smul' r x := by
      ext y
      change LinearMap.trace K V (y.val * (r • x.val)) = (algebraMap (𝓞 K) K r) * _
      rw [← IsScalarTower.algebraMap_smul K, Algebra.mul_smul_comm, map_smul]
      rfl }
  apply Module.Finite.iff_fg.mp
  apply Module.Finite.of_injective T
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply Subtype.ext
  apply trace_separates_image ρ (Submodule.span_le_restrictScalars (𝓞 K) K _ x.property)
  rw [hsp]
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact congrArg Subtype.val (congrFun hx ⟨y, hy⟩)
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, zero_add]
  | smul r a _ ha => rw [Algebra.smul_mul_assoc, map_smul, ha, smul_zero]

omit [FiniteDimensional K V] [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
/-- Apply a finitely generated operator span over the coefficient ring
to every vector of a fixed basis. -/
theorem exists_invariant_span_of_fg_operator_span {R : Type*} [CommRing R] [Algebra R K]
    [Module R V] [IsScalarTower R K V] {ι : Type*} [Finite ι] (b : Basis ι K V)
    (h : (Submodule.span R (Set.range ρ)).FG) :
    ∃ L : Submodule R V, L.FG ∧ Submodule.span K (L : Set V) = ⊤ ∧
      ∀ g x, x ∈ L → ρ g x ∈ L := by
  let N := Submodule.span R (Set.range ρ)
  let ev (i : ι) : Module.End K V →ₗ[R] V :=
    (LinearMap.applyₗ (R := K) (M₂ := V) (b i)).restrictScalars R
  let L := ⨆ i, N.map (ev i)
  have mem (i : ι) (x : Module.End K V) (hx : x ∈ N) : x (b i) ∈ L :=
    Submodule.mem_iSup_of_mem i (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
  refine ⟨L, Submodule.fg_iSup _ (fun i => h.map (ev i)), ?_, ?_⟩
  · apply top_unique
    rw [← b.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact mem i 1 (by rw [← map_one ρ]; exact Submodule.subset_span (Set.mem_range_self _))
  · intro g
    have stable (a : Module.End K V) (ha : a ∈ N) : ρ g * a ∈ N := by
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨u, rfl⟩ := ha
        rw [← map_mul]
        exact Submodule.subset_span (Set.mem_range_self _)
      | zero => rw [mul_zero]; exact N.zero_mem
      | add a b _ _ ha hb => rw [mul_add]; exact N.add_mem ha hb
      | smul r a _ ha => rw [mul_smul_comm]; exact N.smul_mem _ ha
    suffices L ≤ L.comap ((ρ g).restrictScalars R) from fun x hx => this hx
    apply iSup_le
    intro i y hy
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hy
    exact mem i _ (stable a ha)

omit [FiniteDimensional K V] [NumberField K] in
/-- Apply the integral operator span to every vector of a fixed basis. -/
theorem exists_invariant_lattice_of_fg_operator_span {ι : Type*} [Finite ι] (b : Basis ι K V)
    (h : (Submodule.span (𝓞 K) (Set.range ρ)).FG) :
    ∃ L : Submodule (𝓞 K) V, L.FG ∧ Submodule.span K (L : Set V) = ⊤ ∧
      ∀ g x, x ∈ L → ρ g x ∈ L :=
  exists_invariant_span_of_fg_operator_span ρ b h

/-- A finite-dimensional semisimple action with integral character preserves
a full lattice over the given ring of integers. -/
theorem exists_invariant_lattice [ρ.IsSemisimpleRepresentation]
    (h : ∀ g, IsIntegral ℤ (LinearMap.trace K V (ρ g))) :
    ∃ L : Submodule (𝓞 K) V, L.FG ∧ Submodule.span K (L : Set V) = ⊤ ∧
      ∀ g x, x ∈ L → ρ g x ∈ L :=
  exists_invariant_lattice_of_fg_operator_span ρ (Module.finBasis K V)
    (fg_operator_span ρ h)

omit [FiniteDimensional K V] in
/-- Finite lattices are projective over the ring of integers. -/
theorem lattice_projective {L : Submodule (𝓞 K) V} (hL : L.FG) :
    Module.Projective (𝓞 K) L := by
  have : Module.Finite (𝓞 K) L := Module.Finite.iff_fg.mpr hL
  have : IsTorsionFree (𝓞 K) V := IsTorsionFree.trans K
  have := Module.finitePresentation_of_finite (𝓞 K) L
  exact Module.Flat.projective_of_finitePresentation

omit [FiniteDimensional K V] in
/-- Localizing a full lattice recovers the original vector space. -/
theorem lattice_isBaseChange {L : Submodule (𝓞 K) V} (hL : Submodule.span K (L : Set V) = ⊤) :
    IsBaseChange K L.subtype := by
  let S := (𝓞 K)⁰
  have h := isLocalizedModule_id S V K
  have : IsLocalizedModule S L.subtype := {
    map_units := h.map_units
    exists_of_eq := fun e => ⟨1, congrArg _ (L.injective_subtype e)⟩
    surj := by
      intro x
      have hx : x ∈ L.localized' K S (LinearMap.id : V →ₗ[𝓞 K] V) := by
        rw [Submodule.localized'_eq_span]
        simp [hL]
      obtain ⟨a, ha, s, rfl⟩ := hx
      exact ⟨(⟨a, ha⟩, s), IsLocalizedModule.mk'_cancel' _ a s⟩ }
  exact IsLocalizedModule.isBaseChange S K _

/-- An integral form with explicit action and equivariant base change.
The ring of integers and field are unchanged. -/
theorem exists_projective_integral_form [ρ.IsSemisimpleRepresentation]
    (h : ∀ g, IsIntegral ℤ (LinearMap.trace K V (ρ g))) :
    ∃ (L : Submodule (𝓞 K) V) (σ : Representation (𝓞 K) G L)
      (e : TensorProduct (𝓞 K) K L ≃ₗ[K] V),
      Module.Finite (𝓞 K) L ∧ Module.Projective (𝓞 K) L ∧
      (∀ g (x : L), (σ g x : V) = ρ g x) ∧
      (∀ g x, e ((σ g).baseChange K x) = ρ g (e x)) := by
  obtain ⟨L, hfg, hspan, hs⟩ := exists_invariant_lattice ρ h
  let σ : Representation (𝓞 K) G L := {
    toFun g := ((ρ g).restrictScalars (𝓞 K)).restrict (p := L) (q := L) (hs g)
    map_one' := by
      ext x
      change ρ 1 x = x
      rw [map_one, Module.End.one_apply]
    map_mul' g g' := by
      ext x
      change ρ (g * g') x = ρ g (ρ g' x)
      rw [map_mul, Module.End.mul_apply] }
  let hbc := lattice_isBaseChange hspan
  refine ⟨L, σ, hbc.equiv, Module.Finite.iff_fg.mpr hfg, lattice_projective hfg,
    fun _ _ => rfl, ?_⟩
  intro g x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a x => rw [LinearMap.baseChange_tmul, hbc.equiv_tmul, hbc.equiv_tmul, map_smul]; rfl

end CatLib.Frobenius
