/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:29:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.SimpleSupport
public import CatLib.TensorCategory.Module.DualLinear

/-! # Scalar endomorphisms of the identity module functor

For an indecomposable nonzero split semisimple module category,
`End_{Fun_C(M,M)}(Id_M) ≅ k`. A module endomorphism acting by `r` on
a simple acts by `r` on every constituent of its translates under `C`.
See EGNO, *Tensor Categories*, §7.12.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C M : Type*} [Category* C] [MonoidalCategory C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [∀ X : C, (actionLeft M X).Linear k] [LocallyFinite k M] [Nonempty (SimpleClass M)]

/-- A natural endomorphism `a : Id_M → Id_M` compatible with the action
has one scalar value, `a_m = r id_m`, on all objects. -/
theorem ModuleFunctor.id_end_scalar (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m) (a : ModuleFunctor.id C M ⟶ ModuleFunctor.id C M) :
    ∃! r : k, ∀ m : M, a.hom.app m = r • 𝟙 m := by
  let t : 𝟭 M ⟶ 𝟭 M := a.hom
  let i₀ := Classical.choice (inferInstance : Nonempty (SimpleClass M))
  obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id k (show i₀.rep ⟶ i₀.rep from t.app i₀.rep)
  let S : Set (SimpleClass M) := {i | t.app i.rep = r • 𝟙 i.rep}
  have all := irr S ⟨i₀, hr.symm⟩ (by
    intro i hi X n v he j
    obtain ⟨e⟩ := he
    have eq : t.app (X ⊙ₗ i.rep) = r • 𝟙 _ := by
      have w := a.comm X i.rep
      change 𝟙 _ ≫ t.app _ = (actionLeft M X).map (t.app i.rep) ≫ 𝟙 _ at w
      change t.app i.rep = r • 𝟙 i.rep at hi
      rw [Category.id_comp, Category.comp_id, hi, Functor.map_smul, (actionLeft M X).map_id i.rep] at w
      exact w
    let p := e.hom ≫ biproduct.π (fun t => (v t).rep) j
    change t.app (v j).rep = _
    apply (cancel_epi p).mp
    have w : p ≫ t.app (v j).rep = t.app (X ⊙ₗ i.rep) ≫ p := t.naturality p
    rw [w, eq]
    exact (Linear.smul_comp _ _ _ r (𝟙 _) p).trans (by simp [Linear.comp_smul]))
  refine ⟨r, ?_, fun z ht => ?_⟩
  · intro m
    obtain ⟨n, v, ⟨e⟩⟩ := (ss m).exists_rep_decomposition
    apply (cancel_epi e.inv).mp
    apply biproduct.hom_ext'
    intro j
    let i := biproduct.ι (fun t => (v t).rep) j ≫ e.inv
    have w : i ≫ t.app m = t.app (v j).rep ≫ i := t.naturality i
    rw [← Category.assoc, ← Category.assoc]
    change i ≫ t.app m = i ≫ (r • 𝟙 m)
    rw [w, show t.app (v j).rep = _ from all (v j)]
    change (r • 𝟙 (v j).rep) ≫ i = i ≫ (r • 𝟙 m)
    simp [Linear.comp_smul, Linear.smul_comp]
  · exact (smul_left_injective k (id_nonzero i₀.rep)) ((ht i₀.rep).symm.trans hr.symm)

variable [∀ X : C, (actionLeft M X).Additive]

/-- For the actual composition tensor on the dual, the scalar map
`k → End(𝟙_{C*_M})` is an algebra isomorphism. -/
def dualUnitEndEquiv (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m) :
    k ≃ₐ[k] End (𝟙_ (DualModuleCategory C M k)) := by
  apply AlgEquiv.ofBijective (Algebra.ofId _ _)
  constructor
  · intro r t eq
    let i := Classical.choice (inferInstance : Nonempty (SimpleClass M))
    apply smul_left_injective k (id_nonzero i.rep)
    exact congrArg (fun f : End (𝟙_ (DualModuleCategory C M k)) => f.asHom.unmop.hom.hom.app i.rep) eq
  · intro f
    obtain ⟨r, hr, _⟩ := ModuleFunctor.id_end_scalar k irr ss f.asHom.unmop.hom
    refine ⟨r, End.ext ?_⟩
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (hr m).symm

end CatLib
