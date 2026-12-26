/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.AndersonMooreVafa.
-/
module
public import CatLib.Modular.Vafa.Equation
public import CatLib.Modular.Vafa
public import CatLib.TensorCategory.SimpleClass.Properties
public import CatLib.TensorCategory.Ribbon.Properties

@[expose] public section
open CatLib
/-! # The Anderson–Moore–Vafa equation in a braided fusion category with a twist -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If an automorphism `θ` of the identity functor of a linear category acts on the
representative of a class `a` of simple objects by the scalar `t`, then `t ≠ 0`. -/
theorem twist_scalar_ne_zero (θ : 𝟭 C ≅ 𝟭 C) (a : SimpleClass C) {t : k}
    (ht : θ.hom.app a.rep = t • 𝟙 a.rep) : t ≠ 0 := by
  rintro rfl
  rw [zero_smul] at ht
  have h1 : θ.hom.app a.rep ≫ θ.inv.app a.rep = 𝟙 a.rep := by
    rw [← NatTrans.comp_app, Iso.hom_inv_id]
    rfl
  rw [ht, zero_comp] at h1
  exact id_nonzero a.rep h1.symm

end Scalar

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion k C]
  [Fintype (SimpleClass C)]

/-- **The Anderson–Moore–Vafa equation** (Etingof–Gelaki–Nikshych–Ostrik, Theorem 8.18.1) for
a braided fusion category over an algebraically closed field with a twist `θ`: if `θ` acts on
the representative of the class `a` by the scalar `T a`, then, writing `N x y z` for
`fusionMultiplicity k x.rep y.rep z.rep`,
`(T i * T j * T m * T r) ^ (∑ p, N i j p * N p m r)
  = ∏ p, T p ^ (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r)`. -/
theorem amv_equation (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsTwist θ) (T : SimpleClass C → k)
    (hT : ∀ a : SimpleClass C, θ.hom.app a.rep = T a • 𝟙 a.rep) (i j m r : SimpleClass C) :
    (T i * T j * T m * T r)
        ^ (∑ p : SimpleClass C,
            fusionMultiplicity k i.rep j.rep p.rep * fusionMultiplicity k p.rep m.rep r.rep)
      = ∏ p : SimpleClass C, T p ^ (fusionMultiplicity k i.rep j.rep p.rep
            * fusionMultiplicity k p.rep m.rep r.rep
          + fusionMultiplicity k i.rep m.rep p.rep * fusionMultiplicity k j.rep p.rep r.rep
          + fusionMultiplicity k j.rep m.rep p.rep * fusionMultiplicity k i.rep p.rep r.rep) := by
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have hfin := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have hT0 : ∀ p, T p ≠ 0 := fun p => twist_scalar_ne_zero k θ p (hT p)
  refine AndersonMooreVafa.equation (k := k) (fun a : SimpleClass C => a.rep) ?_ ?_ ?_ T hT0 ?_
    i j m r
  · intro p q hpq
    exact finrank_hom_simple_simple_eq_zero_of_not_iso k fun e =>
      hpq (SimpleClass.eq_of_nonempty_rep_iso ⟨e⟩)
  · intro p
    exact finrank_endomorphism_simple_eq_one k p.rep
  · intro x y
    have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
    exact HasSimpleBiproduct.exists_decomposition_out (CatLib.HasSimpleBiproducts.decompose (x.rep ⊗ y.rep))
  · intro p q s f
    exact AndersonMooreVafa.comp_braiding_braiding_eq_smul_of_twist (fun X => θ.hom.app X)
      (fun {X Y} g => by simpa using θ.hom.naturality g) hθ.app_tensor (hT p) (hT q) (hT s) (hT0 p) (hT0 q) f

end Fusion

end CatLib.TensorCategory
