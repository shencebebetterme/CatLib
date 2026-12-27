/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R715.
-/
module

public import CatLib.CategoryTheory.Linear.Boundary.Basic
public import CatLib.CategoryTheory.Linear.SchurIdempotents
public import CatLib.RingTheory.Frobenius.Points
public import Mathlib.RingTheory.Artinian.Ring

/-! # Boundary conditions supported at a point

For split semisimple bulk, the Cardy trace kills the radical at each
point. Testing against an endomorphism of nonzero trace, instead of the
identity, makes the argument independent of the characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.BoundaryTheory
open CategoryTheory Module Frobenius
variable {k C B : Type*} [Field k] [CommRing C] [Algebra k C] [FiniteDimensional k C]
  [Category B] [Preadditive B] [Linear k B] {θC : C →ₗ[k] k} (H : BoundaryTheory θC B)
include H

variable {X : Type*} [Fintype X] [DecidableEq X] (φ : C ≃ₐ[k] (X → k))

/-- The unit of an object is the sum of the images of the points. -/
theorem sum_point (a : B) : ∑ i, H.ι a (φ.symm (Pi.single i 1)) = 𝟙 a := by
  rw [← map_sum, ← map_sum, Finset.univ_sum_single (fun _ : X => (1 : k))]
  show H.ι a (φ.symm 1) = 𝟙 a
  rw [_root_.map_one, H.map_one]

omit [Fintype X] in
/-- On an object supported at the point `i`, `H.ι` is evaluation at `i`. -/
theorem ι_eq_smul {i : X} {a : B} (ha : H.ι a (φ.symm (Pi.single i 1)) = 𝟙 a) (c : C) :
    H.ι a c = φ c i • 𝟙 a := by
  calc H.ι a c = H.ι a c ≫ H.ι a (φ.symm (Pi.single i 1)) := by rw [ha, Category.comp_id]
    _ = φ c i • 𝟙 a := by rw [← H.map_mul, mul_symm_single, map_smul, ha]

omit [Fintype X] in
/-- On an object supported at the point `i`, the adjoint is a multiple of that point. -/
theorem adj_eq_smul {i : X} {a : B} (ha : H.ι a (φ.symm (Pi.single i 1)) = 𝟙 a) (χ : a ⟶ a) :
    H.adj a χ = (H.θ a χ / θC (φ.symm (Pi.single i 1))) • φ.symm (Pi.single i 1) := by
  refine sub_eq_zero.1 (H.bulk_nondegenerate _ fun c => ?_)
  rw [sub_mul, map_sub, sub_eq_zero, H.adjoint, H.ι_eq_smul φ ha, Linear.comp_smul,
    Category.comp_id, map_smul, smul_mul_assoc, map_smul, mul_comm (φ.symm _), mul_symm_single,
    map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have := weight_ne_zero φ H.bulk_nondegenerate i
  field_simp

omit [Fintype X] in
/-- The trace of `η ↦ χ ≫ η ≫ ξ` on the endomorphisms of an object supported at `i`. -/
theorem trace_supported {i : X} {a : B}
    (ha : H.ι a (φ.symm (Pi.single i 1)) = 𝟙 a) (χ ξ : a ⟶ a) :
    LinearMap.trace k (a ⟶ a) (Linear.leftComp k a χ ∘ₗ Linear.rightComp k a ξ) =
      H.θ a χ * H.θ a ξ / θC (φ.symm (Pi.single i 1)) := by
  rw [H.trace_comp_comp, H.adjoint, H.adj_eq_smul φ ha, map_smul, ha, Linear.comp_smul,
    Category.comp_id, map_smul, smul_eq_mul]
  ring

omit [Fintype X] in
/-- The endomorphism algebra of an object supported at one point is semisimple. -/
theorem isSemisimpleRing_end {i : X} {a : B}
    (ha : H.ι a (φ.symm (Pi.single i 1)) = 𝟙 a) : IsSemisimpleRing (End a) := by
  have := H.finite a a
  have : FiniteDimensional k (End a) := Module.Finite.equiv
    (End.linearEquiv (R := k) (X := a)).symm
  have : IsArtinianRing (End a) := IsArtinianRing.of_finite k (End a)
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  by_cases h1 : 𝟙 a = 0
  · apply End.ext
    rw [← Category.comp_id ψ.asHom, h1, Limits.comp_zero]
    rfl
  obtain ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := End a)
  obtain ⟨ξ, hξ⟩ := H.exists_trace_ne_zero h1
  refine End.ext (H.nondegenerate a a ψ.asHom ?_)
  intro χ
  have hmem : (End.of χ * ψ) ∈ Ring.jacobson (End a) := by
    exact Ideal.mul_mem_left _ (End.of χ) hψ
  have hnil : (End.of χ * ψ) ^ N = 0 := by
    have := Ideal.pow_mem_pow hmem N
    rwa [hN] at this
  have hL : IsNilpotent (Linear.leftComp k a (ψ.asHom ≫ χ) ∘ₗ Linear.rightComp k a ξ) := by
    refine ⟨N, ?_⟩
    have key : ∀ n (η : a ⟶ a),
        ((Linear.leftComp k a (ψ.asHom ≫ χ) ∘ₗ Linear.rightComp k a ξ) ^ n :
          Module.End k (a ⟶ a)) η =
          ((End.of χ * ψ) ^ n).asHom ≫ η ≫ ((End.of ξ) ^ n).asHom := by
      intro n η
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ, pow_succ' (End.of ξ)]
        simp [Category.assoc]
    ext η
    rw [key, hnil]
    simp
  have ht := (LinearMap.isNilpotent_trace_of_isNilpotent hL).eq_zero
  rw [H.trace_supported φ ha, div_eq_zero_iff, mul_eq_zero] at ht
  exact (ht.resolve_right (weight_ne_zero φ H.bulk_nondegenerate i)).resolve_right hξ

omit [Fintype X] in
/-- An object supported at a point where some idempotent has one-dimensional corner contains a
simple object. -/
theorem exists_simple_of_corner [IsIdempotentComplete B] {i : X} {a : B}
    (ha : H.ι a (φ.symm (Pi.single i 1)) = 𝟙 a) {p : a ⟶ a} (hp : p ≫ p = p) (hp0 : p ≠ 0)
    (hcorner : ∀ f : a ⟶ a, ∃ c : k, p ≫ f ≫ p = c • p) :
    ∃ s : B, H.ι s (φ.symm (Pi.single i 1)) = 𝟙 s ∧ 𝟙 s ≠ 0 ∧
      ∀ f : s ⟶ s, ∃ c : k, f = c • 𝟙 s := by
  obtain ⟨s, j, e, hje, hej⟩ := IsIdempotentComplete.idempotents_split a p hp
  refine ⟨s, ?_, fun h => hp0 ?_, fun f => ?_⟩
  · rw [← Category.comp_id (H.ι s _), ← hje, ← Category.assoc, H.central s a, ha, Category.comp_id]
  · rw [← hej, ← Category.id_comp j, h, Limits.zero_comp, Limits.comp_zero]
  · obtain ⟨c, hc⟩ := hcorner (e ≫ f ≫ j)
    refine ⟨c, ?_⟩
    have hpj : j ≫ p = j := by rw [← hej, ← Category.assoc, hje, Category.id_comp]
    have hpe : p ≫ e = e := by rw [← hej, Category.assoc, hje, Category.comp_id]
    calc f = (j ≫ e) ≫ f ≫ (j ≫ e) := by simp [hje]
      _ = j ≫ (p ≫ (e ≫ f ≫ j) ≫ p) ≫ e := by
        simp [← hej, Category.assoc, reassoc_of% hje, hje]
      _ = c • 𝟙 s := by rw [hc, Linear.smul_comp, Linear.comp_smul, hpe, hje]

omit [Fintype X] in
/-- A point at which some object is supported carries a simple object. -/
theorem exists_simple_of_ne_zero [IsAlgClosed k] [IsIdempotentComplete B] {i : X}
    {b : B} (hb : H.ι b (φ.symm (Pi.single i 1)) ≠ 0) :
    ∃ s : B, H.ι s (φ.symm (Pi.single i 1)) = 𝟙 s ∧ 𝟙 s ≠ 0 ∧
      ∀ f : s ⟶ s, ∃ c : k, f = c • 𝟙 s := by
  have hP : H.ι b (φ.symm (Pi.single i 1)) ≫ H.ι b (φ.symm (Pi.single i 1)) =
      H.ι b (φ.symm (Pi.single i 1)) := by
    rw [← H.map_mul, mul_symm_single]
    simp
  obtain ⟨a, j, e, hje, hej⟩ := IsIdempotentComplete.idempotents_split b _ hP
  have ha : H.ι a (φ.symm (Pi.single i 1)) = 𝟙 a := by
    rw [← Category.comp_id (H.ι a _), ← hje, ← Category.assoc, H.central a b, ← hej]
    simp [reassoc_of% hje, hje]
  have := H.isSemisimpleRing_end φ ha
  have := H.finite a a
  have : FiniteDimensional k (End a) := Module.Finite.equiv
    (End.linearEquiv (R := k) (X := a)).symm
  obtain ⟨d⟩ := SchurIdempotents.exists_of_semisimple k (End a)
  obtain ⟨z⟩ : Nonempty (Fin d.n) := by
    by_contra h
    obtain ⟨J, _, α, u, v, hsum⟩ := d.full
    have : IsEmpty J := ⟨fun t => h ⟨α t⟩⟩
    have h1 : 𝟙 a = 0 := congrArg End.asHom (hsum.symm.trans (Fintype.sum_empty _))
    exact hb (by rw [← hej, ← Category.id_comp j, h1, Limits.zero_comp, Limits.comp_zero])
  refine H.exists_simple_of_corner φ ha (p := (d.p z).asHom) (congrArg End.asHom (d.idem z))
    (fun h => d.nz z (End.ext h)) fun f => ?_
  obtain ⟨c, hc⟩ := d.scalar z (End.of f)
  exact ⟨c, congrArg End.asHom hc⟩

omit [Fintype X] in
/-- Two objects supported at different points have no morphisms between them. -/
theorem eq_zero_of_ne {i j : X} (hij : i ≠ j) {a b : B}
    (ha : H.ι a (φ.symm (Pi.single i 1)) = 𝟙 a) (hb : H.ι b (φ.symm (Pi.single j 1)) = 𝟙 b)
    (f : a ⟶ b) : f = 0 := by
  rw [← Category.id_comp f, ← ha, H.central a b, H.ι_eq_smul φ hb]
  simp [Ne.symm hij]

end CatLib.BoundaryTheory
