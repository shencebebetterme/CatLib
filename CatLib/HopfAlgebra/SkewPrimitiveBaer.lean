/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:03:55 +08:00
-/
module

public import CatLib.HopfAlgebra.SkewPrimitiveExtensions
public import Mathlib.Algebra.Module.TransferInstance

/-! # Baer operations on extensions of grouplike comodules

We use the concrete vector-space diagrams for extensions of right comodules.
The pullback of two quotient maps consists of pairs with equal projection.
Its Baer sum is the quotient by the antidiagonal copy of the subobject.
For scalar multiplication we push out the inclusion along a scalar.
The classification of extensions respects both operations.
-/

@[expose] public section
noncomputable section
namespace CatLib.GrouplikeExtension
open Coalgebra (skewPrimitive)
open TensorProduct

variable {k : Type*} [Field k] {A : Type*} [AddCommGroup A] [Module k A] [Coalgebra k A]
    {g h : GroupLike k A} (E F G : GrouplikeExtension g h)

/-- A map from the fiber product to the middle term of the sum, given by
`(u,v) ↦ left u + right v`. The equation for coactions is required only on
pairs with equal projection. The two linear maps need not separately respect
coactions. Their restriction is the quotient by the antidiagonal, as proved below. -/
structure BaerDiagram where
  left : E.V →ₗ[k] G.V
  right : F.V →ₗ[k] G.V
  left_i : ∀ a, left (E.i a) = G.i a
  right_i : ∀ a, right (F.i a) = G.i a
  proj : ∀ u v, E.p u = F.p v → G.p (left u + right v) = E.p u
  colinear : ∀ u v, E.p u = F.p v →
    G.ρ.coact (left u + right v) =
      left.rTensor A (E.ρ.coact u) + right.rTensor A (F.ρ.coact v)

/-- Pushing out the subcomodule along multiplication by `r` fixes the
quotient. The two rows of this commutative diagram are short exact. -/
structure ScalarDiagram (r : k) where
  map : E.V →ₗ[k] G.V
  map_i : ∀ a, map (E.i a) = G.i (r * a)
  proj : ∀ u, G.p (map u) = E.p u
  colinear : ∀ u, G.ρ.coact (map u) = map.rTensor A (E.ρ.coact u)

namespace BaerDiagram
variable {E F G} (d : BaerDiagram E F G)

/-- Every element of the middle term of the sum lifts to the fiber product. -/
theorem surjective (z : G.V) :
    ∃ u v, E.p u = F.p v ∧ d.left u + d.right v = z := by
  obtain ⟨u, hu⟩ := E.surj (G.p z)
  obtain ⟨v, hv⟩ := F.surj (G.p z)
  have h := d.proj u v (hu.trans hv.symm)
  obtain ⟨a, ha⟩ := (G.exact (z - (d.left u + d.right v))).mp
    (by rw [map_sub, h, hu, sub_self])
  exact ⟨u + E.i a, v, by simp [hu, hv], by rw [map_add, d.left_i, ha]; abel⟩

/-- The kernel on the fiber product is precisely the antidiagonal. -/
theorem kernel_iff (u : E.V) (v : F.V) (eq : E.p u = F.p v) :
    d.left u + d.right v = 0 ↔ ∃ a, u = E.i a ∧ v = F.i (-a) := by
  constructor
  · intro zero
    have hz : E.p u = 0 := by rw [← d.proj u v eq, zero, map_zero]
    obtain ⟨a, ha⟩ := (E.exact u).mp hz
    obtain ⟨b, hb⟩ := (F.exact v).mp (eq.symm.trans hz)
    have hab : a + b = 0 := by
      apply G.inj
      rw [map_add, map_zero, ← d.left_i, ← d.right_i, ha, hb, zero]
    exact ⟨a, ha.symm, by rw [← hb, eq_neg_of_add_eq_zero_right hab]⟩
  · rintro ⟨a, rfl, rfl⟩
    rw [d.left_i, d.right_i, map_neg, add_neg_cancel]

end BaerDiagram

/-- Every representative of the parameter class is attained by a suitable lift. -/
theorem exists_lift_of_class_eq (x : skewPrimitive k g.val h.val)
    (eq : E.classOf = Submodule.Quotient.mk x) :
    ∃ v : E.V, ∃ hv : E.p v = 1, E.coefficient v hv = x.val := by
  obtain ⟨v, hv⟩ := E.surj 1
  have heq := eq.symm.trans (E.classAt_eq_classOf v hv).symm
  rw [classAt, Submodule.Quotient.eq, trivialLine, Submodule.mem_comap,
    Submodule.mem_span_singleton] at heq
  obtain ⟨c, hc⟩ := heq
  change c • (g.val - h.val) = x.val - E.coefficient v hv at hc
  exact ⟨v + E.i c, by simp [hv], by rw [E.coefficient_change v hv, hc]; abel⟩

private def adaptedMap (v : E.V) (hv : E.p v = 1) (r : k) (z : G.V) : E.V →ₗ[k] G.V :=
  r • (G.i ∘ₗ E.first v hv) + E.p.smulRight z

private theorem adaptedMap_apply (v : E.V) (hv : E.p v = 1) (r : k) (z : G.V) (u : E.V) :
    E.adaptedMap G v hv r z u = r • G.i (E.first v hv u) + E.p u • z := rfl

private theorem adaptedMap_coact (v : E.V) (hv : E.p v = 1) (r : k) (z : G.V) (u : E.V) :
    (E.adaptedMap G v hv r z).rTensor A (E.ρ.coact u) =
      r • (G.i (E.first v hv u) ⊗ₜ[k] g.val) +
      E.p u • (G.i 1 ⊗ₜ[k] (r • E.coefficient v hv) + z ⊗ₜ[k] h.val) := by
  have eu : u = E.i (E.first v hv u) + E.p u • v := by
    simpa [first] using E.coordinates_symm_apply v hv (E.coordinates v hv u)
  conv_lhs => rw [eu]
  simp only [map_add, map_smul, E.coact_i, E.coact_lift v hv, LinearMap.rTensor_tmul]
  simp [adaptedMap_apply, first, hv]
  rw [← smul_tmul', smul_tmul, ← smul_tmul r (G.i 1) (E.coefficient v hv)]
  rfl

/-- The comodule pushout along a scalar has exactly the scaled parameter. -/
theorem scalarDiagram_iff (r : k) :
    Nonempty (ScalarDiagram E G r) ↔ G.classOf = r • E.classOf := by
  obtain ⟨v, hv⟩ := E.surj 1
  constructor
  · rintro ⟨d⟩
    have hz := (d.proj v).trans hv
    have eq : G.coefficient (d.map v) hz = r • E.coefficient v hv := by
      apply G.coefficient_eq_of_coact
      rw [d.colinear, E.coact_lift v hv, map_add, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, d.map_i, mul_one, ← smul_tmul, ← G.i.map_smul, smul_eq_mul, mul_one]
    rw [← G.classAt_eq_classOf _ hz, ← E.classAt_eq_classOf v hv, classAt, classAt,
      ← Submodule.Quotient.mk_smul]
    exact congrArg (Submodule.Quotient.mk (p := trivialLine g h)) (Subtype.ext eq)
  · intro eq
    rw [← E.classAt_eq_classOf v hv, classAt, ← Submodule.Quotient.mk_smul] at eq
    obtain ⟨z, hz, ez⟩ := G.exists_lift_of_class_eq _ eq
    change G.coefficient z hz = r • E.coefficient v hv at ez
    refine ⟨E.adaptedMap G v hv r z, ?_, ?_, ?_⟩
    · intro a
      simp [adaptedMap_apply, first, ← G.i.map_smul]
    · intro u
      simp [adaptedMap_apply, hz]
    · intro u
      rw [adaptedMap_coact, adaptedMap_apply, map_add, map_smul, map_smul, G.coact_i,
        G.coact_lift z hz, ez]

/-- The Baer sum diagram exists exactly for the sum of the two parameters. -/
theorem baerDiagram_iff :
    Nonempty (BaerDiagram E F G) ↔ G.classOf = E.classOf + F.classOf := by
  obtain ⟨v, hv⟩ := E.surj 1
  obtain ⟨w, hw⟩ := F.surj 1
  have same := hv.trans hw.symm
  constructor
  · rintro ⟨d⟩
    have hz := (d.proj v w same).trans hv
    have eq : G.coefficient (d.left v + d.right w) hz =
        E.coefficient v hv + F.coefficient w hw := by
      apply G.coefficient_eq_of_coact
      rw [d.colinear v w same, E.coact_lift v hv, F.coact_lift w hw, map_add, map_add,
        LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, d.left_i, d.right_i, tmul_add, add_tmul]
      abel
    rw [← G.classAt_eq_classOf _ hz, ← E.classAt_eq_classOf v hv, ← F.classAt_eq_classOf w hw,
      classAt, classAt, classAt, ← Submodule.Quotient.mk_add]
    exact congrArg (Submodule.Quotient.mk (p := trivialLine g h)) (Subtype.ext eq)
  · intro eq
    rw [← E.classAt_eq_classOf v hv, ← F.classAt_eq_classOf w hw, classAt, classAt,
      ← Submodule.Quotient.mk_add] at eq
    obtain ⟨z, hz, ez⟩ := G.exists_lift_of_class_eq _ eq
    change G.coefficient z hz = E.coefficient v hv + F.coefficient w hw at ez
    refine ⟨E.adaptedMap G v hv 1 z, F.adaptedMap G w hw 1 0, ?_, ?_, ?_, ?_⟩
    · intro a
      simp [adaptedMap_apply, first]
    · intro a
      simp [adaptedMap_apply, first]
    · intro u t _
      simp [adaptedMap_apply, hz]
    · intro u t eq
      rw [adaptedMap_coact, adaptedMap_coact, adaptedMap_apply, adaptedMap_apply]
      simp only [one_smul, smul_zero, add_zero, zero_tmul, map_add, map_smul, G.coact_i,
        G.coact_lift z hz, ez, tmul_add, smul_add, eq]
      abel

/-- Concrete Yoneda extensions of the right comodule `h` by `g`, modulo
isomorphisms inducing the identity on both ends. -/
def YonedaExt₁ (h g : GroupLike k A) := Quotient (extensionSetoid g h)

/-- The classification, with the Yoneda quotient as its domain. -/
def yonedaEquiv (g h : GroupLike k A) : YonedaExt₁ h g ≃ Parameters g h := extensionClassEquiv g h

/-- The equivalence is used to transport the group laws. The two diagram
criteria below identify the transported operations with the Baer operations. -/
instance : AddCommGroup (YonedaExt₁ h g) := (yonedaEquiv g h).addCommGroup

instance : Module k (YonedaExt₁ h g) := (yonedaEquiv g h).addEquiv.module k

/-- The Yoneda class of a short exact sequence. -/
def yonedaClass : YonedaExt₁ h g := Quotient.mk (extensionSetoid g h) E

/-- EGNO 1.9.12 in the concrete Yoneda model. No finite dimensionality
assumption on the coalgebra or restriction on the characteristic is required. -/
def skewPrimitiveEquiv (g h : GroupLike k A) : Parameters g h ≃ₗ[k] YonedaExt₁ h g :=
  ((yonedaEquiv g h).addEquiv.linearEquiv k).symm

@[simp] theorem skewPrimitiveEquiv_symm_apply :
    (skewPrimitiveEquiv g h).symm E.yonedaClass = E.classOf := rfl

/-- Addition of Yoneda classes is precisely the antidiagonal quotient
of the fiber product, with its induced coaction. -/
theorem yonedaClass_add_iff :
    G.yonedaClass = E.yonedaClass + F.yonedaClass ↔ Nonempty (BaerDiagram E F G) := by
  rw [← (skewPrimitiveEquiv g h).symm.injective.eq_iff, map_add, skewPrimitiveEquiv_symm_apply,
    skewPrimitiveEquiv_symm_apply, skewPrimitiveEquiv_symm_apply, baerDiagram_iff]

/-- Scalar multiplication is precisely pushout on the subcomodule. -/
theorem yonedaClass_smul_iff (r : k) :
    G.yonedaClass = r • E.yonedaClass ↔ Nonempty (ScalarDiagram E G r) := by
  rw [← (skewPrimitiveEquiv g h).symm.injective.eq_iff, map_smul, skewPrimitiveEquiv_symm_apply,
    skewPrimitiveEquiv_symm_apply, scalarDiagram_iff]

/-- The zero class consists exactly of the extensions with a colinear
section of the quotient, specified by the image of `1`. -/
theorem yonedaClass_eq_zero_iff :
    E.yonedaClass = 0 ↔ ∃ v : E.V, E.p v = 1 ∧ E.ρ.coact v = v ⊗ₜ[k] h.val := by
  rw [← (skewPrimitiveEquiv g h).symm.injective.eq_iff, map_zero, skewPrimitiveEquiv_symm_apply]
  constructor
  · intro zero
    obtain ⟨v, hv, eq⟩ := E.exists_lift_of_class_eq 0 (by simpa using zero)
    exact ⟨v, hv, by rw [E.coact_lift v hv, eq]; simp⟩
  · rintro ⟨v, hv, eq⟩
    have cx : E.coefficient v hv = 0 := E.coefficient_eq_of_coact v hv (by simpa using eq)
    rw [← E.classAt_eq_classOf v hv, classAt]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by
      rw [trivialLine, Submodule.mem_comap]
      change E.coefficient v hv ∈ _
      rw [cx]
      exact Submodule.zero_mem _)

end CatLib.GrouplikeExtension
