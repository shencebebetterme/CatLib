/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:13:15 +08:00
-/
module

public import CatLib.HopfAlgebra.Cohomology.Families
public import CatLib.HopfAlgebra.Cohomology.Principal

/-! # Permutation bases for the cyclic periods

Inflating the regular module of a cyclic group along a homomorphism gives
a basis permuted by translation. The tensor product has the product basis
with diagonal translation. When translation identifies the indexing set
with the group, the module is free of rank one.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfCohomology
open CategoryTheory MonoidalCategory ModuleRep
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u
variable (k : Type u) [Field k] {G : Type u} [Group G] {A B : Type} [Group A] [Group B]

/-- A basis on which the group acts by translation on a quotient group. -/
def TranslationBasis (f : G →* A) (X : Diagonal k (MonoidAlgebra k G)) : Prop :=
  ∃ b : Module.Basis A k ((ofModule k (MonoidAlgebra k G)).obj X).V,
    ∀ g a, ((ofModule k (MonoidAlgebra k G)).obj X).ρ (MonoidAlgebra.of k G g) (b a) = b (f g * a)

namespace TranslationBasis

variable {k} {f : G →* A} {g : G →* B} {X Y : Diagonal k (MonoidAlgebra k G)}

theorem tensor (a : TranslationBasis k f X) (b : TranslationBasis k g Y) :
    TranslationBasis k (f.prod g) (X ⊗ Y) := by
  obtain ⟨v,hv⟩ := a
  obtain ⟨w,hw⟩ := b
  let U := (ofModule k (MonoidAlgebra k G)).obj X
  let V := (ofModule k (MonoidAlgebra k G)).obj Y
  let e := underlyingEquiv k (MonoidAlgebra k G) (ModuleRep.tensor U V)
  refine ⟨(v.tensorProduct w).map e.symm, ?_⟩
  rintro x ⟨i,j⟩
  change (ModuleRep.tensor U V).ρ (MonoidAlgebra.single x 1) ((v.tensorProduct w) (i,j)) =
    (v.tensorProduct w) (f x * i, g x * j)
  rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
    ModuleRep.tensor_ρ_apply_tmul, MonoidAlgebra.comul_single, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, TensorProduct.map_tmul, TensorProduct.map_tmul]
  exact congrArg₂ (TensorProduct.tmul k) (hv x i) (hw x j)

theorem unit (k : Type u) [Field k] (G : Type u) [Group G] :
    TranslationBasis k (1 : G →* Unit) (𝟙_ (Diagonal k (MonoidAlgebra k G))) := by
  let e := underlyingEquiv k (MonoidAlgebra k G) (ModuleRep.unit k (MonoidAlgebra k G))
  refine ⟨(Module.Basis.singleton Unit k).map e.symm, ?_⟩
  intro g a
  change Coalgebra.counit (R := k) (MonoidAlgebra.single g (1 : k)) *
    (Module.Basis.singleton Unit k a) = Module.Basis.singleton Unit k _
  rw [MonoidAlgebra.counit_single, Bialgebra.counit_one, one_mul]

/-- The orbit of a single basis vector identifies this module with the regular one. -/
theorem iso_regular (a : TranslationBasis k f X) (hf : Function.Bijective f) :
    Nonempty (ModuleCat.of (MonoidAlgebra k G) (MonoidAlgebra k G) ≅
      (show ModuleCat.{u} (MonoidAlgebra k G) from X)) := by
  obtain ⟨b,hb⟩ := a
  let N : ModuleCat.{u} (MonoidAlgebra k G) := X
  let t := LinearMap.toSpanSingleton (MonoidAlgebra k G) N (b 1)
  let e := (MonoidAlgebra.basis G k).equiv b (Equiv.ofBijective f hf)
  let l : (MonoidAlgebra k G) →ₗ[k] ((ofModule k (MonoidAlgebra k G)).obj N).V := {
    toFun := t
    map_add' := t.map_add
    map_smul' := fun r x => by
      change t (r • x) = algebraMap k (MonoidAlgebra k G) r • t x
      rw [← t.map_smul, smul_eq_mul, Algebra.smul_def] }
  have eq : l = e.toLinearMap := by
    apply (MonoidAlgebra.basis G k).ext
    intro g
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply]
    have y := hb g 1
    rw [mul_one] at y
    exact y
  have bij : Function.Bijective t := show Function.Bijective l from eq ▸ e.bijective
  exact ⟨(LinearEquiv.ofBijective t bij).toModuleIso⟩

theorem finite (a : TranslationBasis k f X) [Finite A] :
    FiniteDimensional k ((Diagonal.forget k (MonoidAlgebra k G)).obj X) := by
  obtain ⟨b,_⟩ := a
  exact Module.Finite.of_basis b

end TranslationBasis

variable (f : G →* A)

/-- Inflation of a representation along a group homomorphism. -/
abbrev inflate : ModuleCat.{u} (MonoidAlgebra k A) ⥤ ModuleCat.{u} (MonoidAlgebra k G) :=
  ModuleCat.restrictScalars (MonoidAlgebra.mapDomainAlgHom k k f).toRingHom

theorem translation_restrict_regular :
    TranslationBasis k f ((inflate k f).obj (ModuleCat.of (MonoidAlgebra k A) (MonoidAlgebra k A))) := by
  let X := (inflate k f).obj (ModuleCat.of (MonoidAlgebra k A) (MonoidAlgebra k A))
  let e : MonoidAlgebra k A ≃ₗ[k] ((ofModule k (MonoidAlgebra k G)).obj X).V := {
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun r x => by
      change r • x = (MonoidAlgebra.mapDomainAlgHom k k f) (algebraMap k (MonoidAlgebra k G) r) * x
      rw [(MonoidAlgebra.mapDomainAlgHom k k f).commutes, Algebra.smul_def] }
  refine ⟨(MonoidAlgebra.basis A k).map e, ?_⟩
  intro g a
  change (MonoidAlgebra.mapDomainAlgHom k k f) (MonoidAlgebra.single g 1) * MonoidAlgebra.single a 1 =
    MonoidAlgebra.single (f g * a) 1
  simp

/-- Inflation preserves the trivial module. -/
def inflateUnit : (inflate k f).obj (trivial k (MonoidAlgebra k A)) ≅
    trivial k (MonoidAlgebra k G) := by
  let a := Bialgebra.counitAlgHom k (MonoidAlgebra k A)
  let b := Bialgebra.counitAlgHom k (MonoidAlgebra k G)
  let π := MonoidAlgebra.mapDomainAlgHom k k f
  have eq : b = a.comp π := by
    ext g
    change Coalgebra.counit (R := k) (MonoidAlgebra.single g (1 : k)) =
      Coalgebra.counit (R := k) (π (MonoidAlgebra.single g 1))
    simp [π]
  exact (ModuleCat.restrictScalarsComp'App π.toRingHom a.toRingHom b.toRingHom
    (congrArg AlgHom.toRingHom eq) (ModuleCat.of k k)).symm

/-- Each cyclic quotient supplies a period with inflated regular modules
in both middle positions. -/
theorem cyclic_period [Finite A] [IsCyclic A] :
    ∃ s : YonedaAlgebra.TwoStep (𝟙_ (Diagonal k (MonoidAlgebra k G))),
      TranslationBasis k f s.P ∧ TranslationBasis k f s.Q := by
  obtain ⟨b,hb⟩ := cyclic_generator k A
  obtain ⟨s,hP,hQ,_⟩ := exists_free_period_of_monogenic k _ b hb
  refine ⟨s.map (inflate k f) (inflateUnit k f), ?_, ?_⟩
  · change TranslationBasis k f ((inflate k f).obj s.P)
    rw [hP]
    exact translation_restrict_regular k f
  · change TranslationBasis k f ((inflate k f).obj s.Q)
    rw [hQ]
    exact translation_restrict_regular k f

end CatLib.HopfCohomology
