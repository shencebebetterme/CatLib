/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.AndersonMooreVafa.
-/
module
public import Canon.Lemmas.AndersonMooreVafa.Equation
public import Canon.Lemmas.TensorCat.AndersonMooreVafa
public import Canon.Lemmas.TensorCat.SimpleClass.Additional
public import Canon.TensorCat.Ribbon.Additional

@[expose] public section
/-! # The Anderson–Moore–Vafa equation in a braided fusion category with a twist -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If an automorphism `θ` of the identity functor of a linear category acts on the
representative of a class `a` of simple objects by the scalar `t`, then `t ≠ 0`. -/
theorem twist_scalar_ne_zero (θ : 𝟭 C ≅ 𝟭 C) (a : SimpleClass C) {t : k}
    (ht : θ.hom.app a.out = t • 𝟙 a.out) : t ≠ 0 := by
  rintro rfl
  rw [zero_smul] at ht
  have h1 : θ.hom.app a.out ≫ θ.inv.app a.out = 𝟙 a.out := by
    rw [← NatTrans.comp_app, Iso.hom_inv_id]
    rfl
  rw [ht, zero_comp] at h1
  exact id_nonzero a.out h1.symm

end Scalar

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
  [Fintype (SimpleClass C)]

/-- **The Anderson–Moore–Vafa equation** (Etingof–Gelaki–Nikshych–Ostrik, Theorem 8.18.1) for
a braided fusion category over an algebraically closed field with a twist `θ`: if `θ` acts on
the representative of the class `a` by the scalar `T a`, then, writing `N x y z` for
`fusionCoeff k x.out y.out z.out`,
`(T i * T j * T m * T r) ^ (∑ p, N i j p * N p m r)
  = ∏ p, T p ^ (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r)`. -/
theorem amv_equation (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsTwist θ) (T : SimpleClass C → k)
    (hT : ∀ a : SimpleClass C, θ.hom.app a.out = T a • 𝟙 a.out) (i j m r : SimpleClass C) :
    (T i * T j * T m * T r)
        ^ (∑ p : SimpleClass C,
            fusionCoeff k i.out j.out p.out * fusionCoeff k p.out m.out r.out)
      = ∏ p : SimpleClass C, T p ^ (fusionCoeff k i.out j.out p.out
            * fusionCoeff k p.out m.out r.out
          + fusionCoeff k i.out m.out p.out * fusionCoeff k j.out p.out r.out
          + fusionCoeff k j.out m.out p.out * fusionCoeff k i.out p.out r.out) := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hT0 : ∀ p, T p ≠ 0 := fun p => twist_scalar_ne_zero k θ p (hT p)
  refine AndersonMooreVafa.equation (k := k) (fun a : SimpleClass C => a.out) ?_ ?_ ?_ T hT0 ?_
    i j m r
  · intro p q hpq
    exact finrank_hom_simple_simple_eq_zero_of_not_iso k fun e =>
      hpq (SimpleClass.eq_of_nonempty_out_iso ⟨e⟩)
  · intro p
    exact finrank_endomorphism_simple_eq_one k p.out
  · intro x y
    exact IsSemisimpleObject.exists_decomposition_out (exists_bicone_simple k (x.out ⊗ y.out))
  · intro p q s f
    exact AndersonMooreVafa.comp_braiding_braiding_eq_smul_of_twist (fun X => θ.hom.app X)
      (fun {X Y} g => by simpa using θ.hom.naturality g) hθ (hT p) (hT q) (hT s) (hT0 p) (hT0 q) f

end Fusion

end TensorCat
